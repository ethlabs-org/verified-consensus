#!/usr/bin/env python3
"""Checks the imports of the layered model (layers/DESIGN.md). Reads the sources only. Used by layers/check.sh.

  layers/imports.py             check them; exit code 1 on a finding
  layers/imports.py --leaves    print the modules that no other module imports
  layers/imports.py --manifest  write layers/lake-manifest.json, with the pins of the root package

The generic layer serves three protocols, so it imports none of them. Simplex and the longest chain show that nothing
in it is made for Goldilocks, so each of them reaches only the generic layer and itself.
"""
import json, re, sys
from pathlib import Path

ROOT, LIB = Path(__file__).resolve().parent.parent, 'ConsensusLeanLayers'
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
GENERIC = ('ConsensusLean.Init', f'{LIB}.Generic')
ONLY = {f'{LIB}.Generic': GENERIC,
        f'{LIB}.Simplex': (*GENERIC, f'{LIB}.Simplex'),
        f'{LIB}.LongestChain': (*GENERIC, f'{LIB}.LongestChain')}


def under(m, prefix): return m == prefix or m.startswith(prefix + '.')


def modules():
    here = ROOT / 'layers'
    return {'.'.join(f.relative_to(here).with_suffix('').parts): IMPORT.findall(f.read_text())
            for f in sorted((here / LIB).rglob('*.lean'))}


def check(mods):
    bad = []
    for m, imports in mods.items():
        for i in imports:
            if under(i, LIB) and i not in mods:
                bad.append(f'{m} imports {i}, which does not exist')
            elif not under(i, LIB) and not under(i, 'ConsensusLean') and not under(i, 'Mathlib'):
                bad.append(f'{m} imports {i}: only the library, the layers and Mathlib are allowed')
    for start, only in ONLY.items():
        path = {m: [m] for m in mods if under(m, start)}
        if not path:
            bad.append(f'{start} has no module')
        for m in (todo := list(path)):  # breadth first, with a shortest path to each module; todo grows
            if not any(under(m, p) for p in only):
                bad.append(f'{start} may not reach {m}: {" -> ".join(path[m])}')
                continue
            for i in mods.get(m, []):
                if i not in path and not under(i, 'Mathlib'):
                    path[i] = [*path[m], i]
                    todo.append(i)
    return bad


def manifest():
    m = json.loads((ROOT / 'lake-manifest.json').read_text())
    for p in m['packages']:
        p['inherited'] = True
    m['packages'].insert(0, {'type': 'path', 'scope': '', 'name': m['name'], 'manifestFile': 'lake-manifest.json',
                             'inherited': False, 'dir': '..', 'configFile': 'lakefile.toml'})
    m.update(name='«consensus-lean-layers»', packagesDir='../.lake/packages')
    (ROOT / 'layers/lake-manifest.json').write_text(json.dumps(m, indent=1) + '\n')


if __name__ == '__main__':
    if sys.argv[1:] == ['--manifest']:
        manifest()
    elif sys.argv[1:] == ['--leaves']:
        mods = modules()
        print('\n'.join(sorted(mods.keys() - {i for v in mods.values() for i in v})))
    elif not sys.argv[1:]:
        for b in (bad := check(modules())):
            print('FAIL', b)
        print(f'imports: {"FAILED" if bad else "passed"} ({len(bad)} findings)')
        sys.exit(bool(bad))
    else:
        sys.exit(__doc__)
