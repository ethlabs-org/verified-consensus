#!/usr/bin/env python3
"""Self-test of scripts/broken-proofs.py on a throwaway repository: one change breaks proofs in modules above each other.
The list must be exact, and neither the build folders nor Lake's cache may change."""
from pathlib import Path
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
HEAD = 'module\n{}\npublic section\n'

SOURCES = {
    # `size` becomes 2; its other facts stay true
    'Base': HEAD.format('') + '@[expose] def size : Nat := 1\ntheorem size_eq : size = 1 := rfl\ntheorem size_pos : 0 < size := by decide\n',
    # looks the same afterwards, but passes `size` on
    'Exports': HEAD.format('public import Fix.Base') + 'theorem exports : 0 < size + 1 := Nat.succ_pos _\n',
    # reaches `size` only through the unchanged module
    'Through': HEAD.format('public import Fix.Exports') + 'theorem through : size + 1 = 2 := rfl\n',
    # uses a lemma that is broken below: its statement is still there, so only the second proof is broken
    'Above': HEAD.format('public import Fix.Through') + 'theorem fine : size + 1 = 2 := through\ntheorem above : size * 3 = 3 := rfl\n',
    # pins the axioms of a broken proof: counted, not listed
    'Pinned': HEAD.format('public import Fix.Above') + "/-- info: 'above' does not depend on any axioms -/\n#guard_msgs in #print axioms above\n",
    # its private import is invisible to `Outside`, which needs no check
    'Private': HEAD.format('import Fix.Base') + 'theorem inside : ∃ n : Nat, 0 < n := ⟨size, size_pos⟩\n',
    'Outside': HEAD.format('public import Fix.Private') + 'theorem outside : ∃ n : Nat, 0 < n := inside\n',
    # the edited file has an error only with the option of the lakefile
    'Option': HEAD.format('') + 'theorem option (n : Nat) : n = n := rfl\n',
}
# a library with its own source folder, built on the other one
OVER = {'Low': HEAD.format('public import Fix.Above') + 'theorem low : size * 3 = 3 := rfl\n',
        'High': HEAD.format('public import Over.Low') + 'theorem high : 0 < size := size_pos\n'}
EXPECTED = {'Low.lean': {'low'}, 'Base.lean': {'size_eq'}, 'Through.lean': {'through'}, 'Above.lean': {'above'}, 'Option.lean': {'option'}}


spec = importlib.util.spec_from_file_location('broken_proofs', ROOT / 'scripts/broken-proofs.py')
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)


def main():
    failures = 0

    def expect(what, ok, detail=''):
        nonlocal failures
        print(f"  {'ok  ' if ok else 'FAIL'}  {what}")
        if not ok: failures += 1; print(detail)

    with tempfile.TemporaryDirectory(prefix='broken-proofs-test-') as d:
        d = Path(d)
        base, tree = d / 'base', d / 'tree'
        env = dict(os.environ, LAKE_ARTIFACT_CACHE='true', LAKE_RESTORE_ARTIFACTS='true', LAKE_CACHE_DIR=str(d / 'cache'),
                   TMPDIR=str(d / 'tmp'), GIT_CONFIG_GLOBAL='/dev/null', GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t',
                   GIT_COMMITTER_NAME='t', GIT_COMMITTER_EMAIL='t@t')

        def run(*cmd, cwd):
            r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

        def listed(cwd): return run(sys.executable, '-I', str(ROOT / 'scripts/broken-proofs.py'), str(base), '-j', '2', cwd=cwd)

        def state():
            return {str(f): hashlib.sha256(f.read_bytes()).hexdigest() for top in (base, tree, d / 'cache')
                    for f in sorted(top.rglob('*')) if f.is_file() and '.git' not in f.parts}

        (d / 'tmp').mkdir()
        (base / 'Fix').mkdir(parents=True)
        (base / 'lean-toolchain').write_text((ROOT / 'lean-toolchain').read_text())
        (base / 'lakefile.toml').write_text(
            'name = "fixture"\ndefaultTargets = ["Fix"]\n[leanOptions]\nautoImplicit = false\nweak.linter.none = true\n'
            '[[lean_lib]]\nname = "Fix"\nglobs = ["Fix.+"]\n'
            '[[lean_lib]]\nname = "Over"\nsrcDir = "top"\nglobs = ["Over.+"]\n')
        (base / '.gitignore').write_text('/.lake\n')
        for n, t in SOURCES.items(): (base / f'Fix/{n}.lean').write_text(t)
        (base / 'top/Over').mkdir(parents=True)
        for n, t in OVER.items(): (base / f'top/Over/{n}.lean').write_text(t)
        rc, out = run('lake', 'build', 'Fix', 'Over', cwd=base)
        expect('the base builds', rc == 0, out)
        for cmd in (['init', '-q'], ['add', '-A'], ['commit', '-qm', 'base'], ['worktree', 'add', '-q', str(tree)]):
            rc, out = run('git', *cmd, cwd=base)
            expect(f'git {cmd[0]}', rc == 0, out)

        rc, out = listed(tree)
        expect('no change, nothing broken', rc == 0 and out == 'no module of the library has changed\n', out)
        f = tree / 'Fix/Base.lean'
        f.write_text(f.read_text().replace('Nat := 1', 'Nat := 2'))
        f = tree / 'Fix/Option.lean'
        f.write_text(f.read_text().replace('(n : Nat)', '(n : α)'))
        before = state()
        rc, out = listed(tree)
        got = {}
        for l in out.split('\n'):
            if l.startswith(('Fix/', 'top/Over/')): file = got.setdefault(l.split('/')[-1], set())
            elif (m := re.match(r'  \d+: (\w+): ', l)): file.add(m[1])
        expect('it lists every broken proof, and no other', rc == 1 and got == EXPECTED, f'{got}\n{out}')
        expect('it checks what sees the change, and stops at a module that hides it', 'checked 9 of the 10 modules' in out, out)
        expect('it counts a pinned output that differs', '1 `#guard_msgs` checks' in out, out)
        expect('nothing in the checkouts or the cache has changed', state() == before)
        expect('no temporary files remain', not any((d / 'tmp').iterdir()))

        for what, code, errors, written, usable in (
                ('a clean module', 0, [], True, True), ('a broken proof', 1, ['e'], True, True),
                ('a helper that dies', -9, [], False, False), ('a helper that fails after an error', 2, ['e'], False, False),
                ('no output', 0, [], False, False), ('a failure without an error', 1, [], True, False)):
            expect(f'{what}: {"used" if usable else "refused"}', (tool.incomplete(code, errors, written) is None) == usable)
        whole = f.read_text()
        f.write_text(whole.replace('public section', 'import Fix.Gone\npublic section'))
        rc, out = listed(tree)
        expect('it stops at a module that it cannot check', rc == 2 and 'Fix/Option.lean: the helper' in out, out)
        f.write_text(whole)
        f = tree / 'Fix/Base.lean'
        whole = f.read_text()
        f.write_text(whole.replace('public section', 'import Fix.Above\npublic section'))
        rc, out = listed(tree)
        expect('it refuses an import cycle', rc == 2 and 'import each other' in out and 'Fix.Above' in out, out)
        f.write_text(whole)
        expect('no temporary files remain after a stop', not any((d / 'tmp').iterdir()))

        (tree / 'lakefile.toml').write_text((tree / 'lakefile.toml').read_text().replace('autoImplicit = false', 'autoImplicit = true'))
        rc, out = listed(tree)
        expect('it refuses a changed option', rc == 2 and 'use lake build' in out, out)
        run('git', 'checkout', '-q', 'lakefile.toml', cwd=tree)
        (base / 'Fix/Base.lean').write_text(SOURCES['Base'] + '\n')
        rc, out = listed(tree)
        expect('it refuses an edited base', rc == 2 and 'has edits' in out, out)
    print(f'broken-proofs self-test: {failures} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
