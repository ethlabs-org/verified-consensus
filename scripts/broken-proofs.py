#!/usr/bin/env python3
"""Every proof that the present state of the library breaks, in one pass (report only, no gate).

  python3 -I scripts/broken-proofs.py <built checkout> [-j N]

Run it in the checkout with the change. <built checkout> is another checkout of the repository, for example a worktree
of the commit that the change starts from, unedited and built with
`LAKE_RESTORE_ARTIFACTS=true lake build ConsensusLean ConsensusLeanLayers`.

`lake build` reports errors only in modules whose imports all build. This checks the changed modules and what depends
on them, and goes on past errors: a declaration with a broken proof keeps its statement for the modules above. Like
Lake, it stops where a rebuilt module looks the same from outside; a module that rests on a broken proof does not,
since Lean records the `sorry` with each theorem. The list is for the present statements: once you restate a lemma,
run it again. It covers the default targets and the libraries with a source folder of their own (the layers), without
their linters, and not the tests.

It writes only to a temporary folder. The exit code is 1 if a proof is broken, and 2 if it could not check everything:
then the list is not complete. It is best effort in any case: `lake build` stays the check."""
import argparse
import collections
import concurrent.futures as cf
import filecmp
import graphlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
IMPORT = re.compile(r'^(public )?(?:meta )?import (all )?(\S+)', re.M)
DECL = re.compile(r'^(?:@\[.*?\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*'
                  r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(\S+)')
OLEAN = '.lake/build/lib/lean'
PARTS = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')


class Stop(Exception):
    """The list cannot be made, or not completed."""


def run(*cmd, cwd, **kw):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, **kw)
    if r.returncode: raise Stop(f"{' '.join(map(str, cmd))} failed:\n{r.stdout}{r.stderr}")
    return r.stdout


def incomplete(code, errors, written):
    """Why the result of PastErrors.lean for one module cannot be used, or None. It exits with 1 exactly if it reports
    errors, and writes the module either way."""
    if code not in (0, 1): return f'the helper stopped with {code}'
    if not written: return 'the helper wrote no output'
    if code != bool(errors): return f'the helper exited with {code}, but reported {len(errors)} errors'
    return None


def config(tree):
    """The package's name, and of each library that it covers the options, without linters, and the source folder."""
    c = tomllib.loads((tree / 'lakefile.toml').read_text())
    libs, folder = {}, {}
    for lib in c['lean_lib']:
        if lib['name'] in c['defaultTargets'] or 'srcDir' in lib:
            opts = {}
            def add(d, prefix=''):
                for k, v in d.items():
                    if isinstance(v, dict): add(v, f'{prefix}{k}.')
                    elif 'linter.' not in prefix + k: opts[prefix + k] = str(v).lower() if isinstance(v, bool) else str(v)
            add(c.get('leanOptions', {}))
            add(lib.get('leanOptions', {}))
            libs[lib['name']] = [f'{k}={v}' for k, v in opts.items()] + ['linter.all=false']
            folder[lib['name']] = lib.get('srcDir', '.')
    return c['name'], libs, folder


class Library:
    """The modules of a checkout with their imports, read from the sources."""
    def __init__(self, tree, folder):
        self.path = {'.'.join(f.relative_to(tree / d).with_suffix('').parts): f for lib, d in folder.items()
                     for f in [*(tree / d / lib).rglob('*.lean')]}
        self.imports, self.open, self.closed = {}, {}, set()
        for m, f in self.path.items():
            text = f.read_text()
            found = [(bool(p), bool(a), x) for p, a, x in IMPORT.findall(text) if x.split('.')[0] in folder]
            self.imports[m] = found
            if re.search(r'^module\b', text, re.M): self.closed.add(m)
        self.users = collections.defaultdict(set)
        for m, found in self.imports.items():
            for _, _, x in found: self.users[x].add(m)

    def sees(self, m):
        """The modules whose public part `m` can use, and those whose private part it can use too: its imports, and what
        they re-export. `import all`, and a file that is no `module`, see everything."""
        public, private = set(), set()
        todo = [(x, all_ or m not in self.closed) for _, all_, x in self.imports.get(m, ())]
        while todo:
            x, all_ = todo.pop()
            if x in (private if all_ else public): continue
            public.add(x)
            if all_: private.add(x)
            for exported, _, y in self.imports.get(x, ()):
                if exported or all_: todo.append((y, all_))
        return public, private

    def cone(self, start):
        cone, todo = set(start), list(start)
        while todo:
            for u in self.users[todo.pop()]:
                if u not in cone: cone.add(u); todo.append(u)
        return cone


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('built', type=Path)
    ap.add_argument('-j', type=int, default=4, metavar='N', help='modules at a time (default 4)')
    a = ap.parse_args()
    tree, built = (Path(run('git', 'rev-parse', '--show-toplevel', cwd=d).strip()) for d in ('.', a.built))
    if tree == built: raise Stop('<built checkout> must be another checkout')
    package, libs, folder = config(tree)
    paths = [str(Path(d, lib)) for lib, d in folder.items()]
    base = run('git', 'rev-parse', 'HEAD', cwd=built).strip()
    if run('git', 'status', '--porcelain', '--', *paths, cwd=built): raise Stop(f'{built} has edits')
    same = lambda f: (tree / f).read_bytes() == (built / f).read_bytes()
    if config(built) != (package, libs, folder) or not all(map(same, ('lean-toolchain', 'lake-manifest.json'))):
        raise Stop('the change is to the toolchain, a dependency or an option, so every module changes: use lake build')
    run('lake', 'build', '--no-build', *libs, cwd=built)

    lib = Library(tree, folder)
    # the module of a file: its path from the source folder of its library
    module = lambda f: next('.'.join(Path(f).relative_to(d).with_suffix('').parts) for x, d in folder.items()
                            if Path(f).is_relative_to(Path(d, x)))
    changed = {module(f) for f in
               (run('git', 'diff', '--name-only', base, '--', *paths, cwd=tree)
                + run('git', 'ls-files', '-o', '--exclude-standard', '--', *paths, cwd=tree)).split('\n') if f.endswith('.lean')}
    cone = lib.cone(changed) & set(lib.path)
    if not cone: print('no module of the library has changed'); return 0
    waiting = {m: {x for _, _, x in lib.imports[m]} & cone for m in cone}
    try: graphlib.TopologicalSorter(waiting).prepare()
    except graphlib.CycleError as e: raise Stop('these modules import each other: ' + ' <- '.join(e.args[1]))

    with tempfile.TemporaryDirectory(prefix='broken-proofs-') as tmp:
        tmp = Path(tmp)
        prefix = Path(run('lean', '--print-prefix', cwd=tree).strip())
        run('lean', '-c', tmp / 'main.c', 'PastErrors.lean', cwd=HERE)
        run(prefix / 'bin/leanc', '-o', tmp / 'past-errors', tmp / 'main.c', '-rdynamic', '-lleanshared',
            f'-L{prefix}/lib/lean', f'-Wl,-rpath,{prefix}/lib/lean', cwd=tree)
        # the modules as they are now: links to the built ones, each replaced once it is checked again
        for m in lib.path:
            old = built / OLEAN / m.replace('.', '/')
            new = tmp / 'lib' / m.replace('.', '/')
            new.parent.mkdir(parents=True, exist_ok=True)
            for p in PARTS:
                if Path(f'{old}{p}').exists(): os.symlink(f'{old}{p}', f'{new}{p}')
                elif p == '.olean' and m not in changed:
                    raise Stop(f'{old}{p} is missing: run `LAKE_RESTORE_ARTIFACTS=true lake build` in {built}')
        lean_path = [p for p in run('lake', 'env', 'printenv', 'LEAN_PATH', cwd=built).strip().split(':')
                     if Path(p).resolve() != (built / OLEAN).resolve()]
        env = dict(os.environ, LEAN_PATH=':'.join([str(tmp / 'lib'), *lean_path]))
        differs = {'public': set(changed - set(lib.path)), 'private': set(changed - set(lib.path))}

        def check(m):
            """The errors of `m`, or None if nothing that it sees has changed."""
            public, private = lib.sees(m)
            if m not in changed and not public & differs['public'] and not private & differs['private']: return None
            out = tmp / 'new' / m
            out.mkdir(parents=True)
            r = subprocess.run([tmp / 'past-errors', lib.path[m], m, package, out / 'm.olean', *libs[m.split('.')[0]]],
                               cwd=tree, env=env, capture_output=True, text=True)
            lines = lib.path[m].read_text().split('\n')
            errors = []
            for e in map(json.loads, filter(None, r.stdout.split('\n'))):
                n = e['pos']['line']
                names = (d[1] for l in reversed(lines[:n]) if (d := DECL.match(l)))
                errors.append((n, next(names, '-'), e['data'].split('\n')[0]))
            if why := incomplete(r.returncode, errors, (out / 'm.olean').exists()):
                raise Stop('\n'.join([f'{lib.path[m].relative_to(tree)}: {why}',
                                      *(f'  {n}: {d}: {e}' for n, d, e in errors), r.stderr.strip()[-500:]]))
            old = built / OLEAN / m.replace('.', '/')
            for p in PARTS:
                new = out / f'm{p}'
                if not new.exists(): continue
                if not (Path(f'{old}{p}').exists() and filecmp.cmp(new, f'{old}{p}', shallow=False)):
                    if p == '.olean': differs['public'].add(m)
                    if p in ('.olean', '.olean.private'): differs['private'].add(m)
                os.replace(new, tmp / 'lib' / f"{m.replace('.', '/')}{p}")  # replaces the link, not the built file
            shutil.rmtree(out)
            return errors

        start, done, checked, broken, decls, guards = time.time(), 0, 0, 0, 0, 0
        height = {}

        def rank(m):  # the longest chain of modules that wait for `m`: these go first
            if m not in height: height[m] = 1 + max((rank(u) for u in lib.users[m] if u in cone), default=0)
            return height[m]
        sys.setrecursionlimit(10000)
        ready, live = [m for m in cone if not waiting[m]], {}
        with cf.ThreadPoolExecutor(a.j) as pool:
            while ready or live:
                ready.sort(key=rank)
                while ready and len(live) < a.j:
                    m = ready.pop()
                    live[pool.submit(check, m)] = m
                for f in cf.wait(live, return_when=cf.FIRST_COMPLETED).done:
                    m, errors = live.pop(f), f.result()
                    done += 1
                    checked += errors is not None
                    # a pinned output that differs follows from a broken proof below, so it is only counted
                    pinned = [e for e in errors or () if 'Docstring on `#guard_msgs`' in e[2]]
                    guards += len(pinned)
                    if errors := [e for e in errors or () if e not in pinned]:
                        broken += 1
                        decls += len({d for _, d, _ in errors})
                        print(lib.path[m].relative_to(tree), *(f'  {n}: {d}: {e}' for n, d, e in errors), sep='\n', flush=True)
                    for u in lib.users[m] & cone:
                        waiting[u].discard(m)
                        if not waiting[u]: ready.append(u)
    if done != len(cone): raise Stop(f'only {done} of {len(cone)} modules were reached')
    print(f'{decls} broken declarations in {broken} files; checked {checked} of the {len(cone)} modules that depend on '
          f'the change, in {time.time() - start:.0f} s')
    if guards: print(f'and {guards} `#guard_msgs` checks whose output differs, mostly since a proof below them is broken')
    return 1 if broken or guards else 0


if __name__ == '__main__':
    try: sys.exit(main())
    except Stop as e:
        print(f'broken-proofs: {e}', file=sys.stderr)
        sys.exit(2)
