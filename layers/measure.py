#!/usr/bin/env python3
"""Measure a layered model. Run from the repository root; needs Python 3.11.

  layers/measure.py read [LEVEL]     text a reader of each level reads, and leaks
  layers/measure.py cost REV1 REV2   what an extension cost: new files, edits to existing ones
  layers/measure.py rebuild REV1 REV2 TARGET...
                                     modules and seconds that `lake build TARGET...` needs at REV2 after
                                     a complete build of it at REV1 (the tree must be clean)

`read` uses layers/levels.toml:

  [[level]]
  name = "paper"
  text = ["ConsensusLeanTest.Layers.X.Paper"]     # the modules whose statements the reader reads
  obligations = ["ConsensusLeanTest.Layers.X.PaperObligations"]  # each `def … : Prop` still to be proved
  proof = ["ConsensusLeanTest.Layers.X.PaperProof"]
  features = []                                   # features this level has on purpose
  [[feature]]
  name = "fast-locks"
  modules = ["ConsensusLeanTest.Layers.X.FastLocks"]  # its text and proofs
  [[detail]]                                      # modules that belong to a more detailed level only
  level = "node"
  modules = ["ConsensusLeanTest.Layers.X.Node"]

The text of a level is the import closure of its `text` modules inside this repository, without
ConsensusLean.Init. Lines are counted without comments and blank lines, and without the proofs of
theorems that sit in text modules (a statement counts, its proof does not).
"""
import re, subprocess, sys, time, tomllib
from pathlib import Path

IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
DEF = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:abbrev|def)\b', re.M)
SKIP = {'ConsensusLean.Init'}
ROOTS = {'ConsensusLean.lean', 'ConsensusLeanTest.lean'}


def path(m): return Path(m.replace('.', '/') + '.lean')


def strip(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith('/-', i): depth += 1; i += 2
        elif depth and t.startswith('-/', i): depth -= 1; i += 2
        elif depth: out.append('\n' if t[i] == '\n' else ''); i += 1
        elif t.startswith('--', i):
            while i < len(t) and t[i] != '\n': i += 1
        else: out.append(t[i]); i += 1
    return ''.join(out)


def lines(t): return sum(1 for l in t.split('\n') if l.strip())


def statement_lines(t):
    """Code lines, with the proof of each theorem or lemma dropped (up to the next column-0 word)."""
    n, skipping, intheorem = 0, False, False
    for l in strip(t).split('\n'):
        if not l.strip(): continue
        if not l[0].isspace():
            skipping = False
            intheorem = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private |protected )*(?:theorem|lemma)\b', l) is not None
        if skipping: continue
        n += 1
        if intheorem and re.search(r':=(\s|$)', l): skipping = True
    return n


def closure(mods):
    seen, todo = set(), list(mods)
    while todo:
        m = todo.pop()
        if m in seen or m in SKIP or not path(m).exists(): continue
        seen.add(m)
        todo += IMPORT.findall(path(m).read_text())
    return seen


def read(only=None):
    c = tomllib.loads(Path('layers/levels.toml').read_text())
    bad = False
    for L in c['level']:
        if only and L['name'] != only: continue
        cl = closure(L['text'])
        total = sum(len(path(m).read_text().split('\n')) - 1 for m in cl)
        print(f"{L['name']}: {len(cl)} text files, {total} lines, "
              f"{sum(statement_lines(path(m).read_text()) for m in cl)} code lines to read; "
              f"proofs {sum(lines(strip(path(m).read_text())) for m in L.get('proof', []))} code lines of its own; "
              f"obligations {sum(len(DEF.findall(strip(path(m).read_text()))) for m in L.get('obligations', []))}")
        for F in c.get('feature', []):
            hit = cl & set(F['modules'])
            if hit and F['name'] not in L.get('features', []):
                bad = True; print(f"  LEAK: feature {F['name']}: {sorted(hit)}")
        for D in c.get('detail', []):
            hit = cl & set(D['modules'])
            if hit and D['level'] != L['name'] and D['level'] not in L.get('above', []):
                bad = True; print(f"  LEAK: detail of {D['level']}: {sorted(hit)}")
        for m in sorted(cl): print('   ', m)
    sys.exit(bad)


def git(*a): return subprocess.run(['git', *a], check=True, capture_output=True, text=True).stdout


def cost(a, b):
    status = dict(reversed(l.split('\t')[:2]) for l in git('diff', '--no-renames', '--name-status', a, b).splitlines())
    new, edit, gone = [], [], []
    for l in git('diff', '--no-renames', '--numstat', a, b).splitlines():
        p, m, f = l.split('\t')
        if f in ROOTS or not f.endswith('.lean'): continue
        {'A': new, 'D': gone}.get(status[f], edit).append((f, int(p), int(m)))
    print(f'new files {len(new)}, {sum(x[1] for x in new)} lines; edited files {len(edit)}, '
          f'+{sum(x[1] for x in edit)} -{sum(x[2] for x in edit)}; deleted files {len(gone)}, '
          f'{sum(x[2] for x in gone)} lines')
    for t, xs in ('new', new), ('edited', edit), ('deleted', gone):
        for f, p, m in xs: print(f'  {t} {f} +{p} -{m}')


def rebuild(a, b, targets):
    if git('status', '--porcelain'): sys.exit('the tree must be clean')
    here = git('rev-parse', '--abbrev-ref', 'HEAD').strip()
    here = git('rev-parse', 'HEAD').strip() if here == 'HEAD' else here
    try:
        git('checkout', '-q', a)
        have = [t for t in targets if path(t).exists()]
        subprocess.run(['lake', 'build', *have], check=True, stdout=subprocess.DEVNULL)
        git('checkout', '-q', b)
        t0 = time.time()
        out = subprocess.run(['lake', 'build', *targets], check=True, capture_output=True, text=True).stdout
        print(f'{len(re.findall(r"Built ConsensusLean", out))} modules, {time.time() - t0:.1f} s wall')
    finally:
        git('checkout', '-q', here)


if __name__ == '__main__':
    match sys.argv[1:]:
        case ['read']: read()
        case ['read', x]: read(x)
        case ['cost', a, b]: cost(a, b)
        case ['rebuild', a, b, *t] if t: rebuild(a, b, t)
        case _: sys.exit(__doc__)
