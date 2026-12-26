#!/usr/bin/env python3
"""Recovery fails when finality limits the chain (Level/Framed): one run, with every rule checked.

Three honest validators a, b, c, nobody faulty, and k = 2. Slots 1 to 9 are bad: a and b hear only each other, c hears
only itself. a and b lock on x1 and then on x2, and sign votes to leave heights 1 and 2. From slot 10 on all slots are
good, with only c awake. c confirms y in slot 12, as recovery after 2 * k - 2 slots promises. In slot 14 a chain with the
votes of a and b reaches c. It is two heights ahead of y, so y is no longer allowed, and c confirms x1 from slot 15 on.
From slot 16 on nothing changes, so checking up to slot 30 covers the run.
"""
K, G, END = 2, 10, 30
BLOCKS = ['-', 'x1', 'x2', 'x3', 'y']
UP = {'-': [], 'x1': ['-'], 'x2': ['-', 'x1'], 'x3': ['-', 'x1', 'x2'], 'y': ['-']}
le = lambda a, b: a == b or a in UP[b]
one = lambda a, b: le(a, b) or le(b, a)
HEIGHT = {'-': 1, 'x1': 1, 'x2': 2, 'x3': 3, 'y': 1}
LEAVING = {b: set() for b in BLOCKS} | {'x2': {('a', 1, 'x1'), ('b', 1, 'x1')}}
LEAVING['x3'] = LEAVING['x2'] | {('a', 2, 'x2'), ('b', 2, 'x2')}
# (block, parent) that a node receives as the only proposal of a slot
PROPOSED = {(1, 'a'): ('x1', '-'), (1, 'b'): ('x1', '-'), (1, 'c'): ('y', '-'), (5, 'a'): ('x2', 'x1'),
            (5, 'b'): ('x2', 'x1'), (15, 'c'): ('x1', '-')}
voters = lambda s: 'abc' if s < G else 'c'
awake = lambda s: 'abc' if s < G - 1 else 'c'
peers = lambda v: 'c' if v == 'c' else 'ab'


def chains(v, s):
    known = {'-'}
    if v == 'c': known |= ({'y'} if s >= 2 else set()) | ({'x1', 'x2', 'x3'} if s >= 14 else set())
    else: known |= {b for b, t in (('x1', 2), ('x2', 5), ('x3', 9)) if s >= t}
    return known


def allowed(v, s):   # the finalized block is genesis throughout
    known = chains(v, s)
    return {b for b in BLOCKS if any(le(b, c) and all(HEIGHT[d] <= HEIGHT[c] + 1 for d in known) for c in known)}


def seen(v, s): return {(x, vote[s, x]) for x in voters(s) if s == 0 or x in peers(v)}


def majority(votes, C): return len({x for x, _ in votes}) < 2 * len({x for x, X in votes if le(C, X)})


def locks(v, j, s):   # LockRule.within of slow locks
    if j + 1 < K or s > j + K or any((v, i) not in result for i in range(j + 1 - K, j + 1)): return set()
    return {X for X in BLOCKS if all(le(X, result[v, i]) for i in range(j + 1 - K, j + 1))
            and all(X in allowed(v, t) or X == '-' for t in range(j + 1, s + 1))}


def locked(v, s): return {X for j in range(s - 1) for X in locks(v, j, s)}


def top(candidates):
    best = [b for b in candidates if all(le(c, b) for c in candidates)]
    assert len(best) == 1, 'the highest block exists'
    return best[0]


vote, result, confirmed = {(0, x): '-' for x in 'abc'}, {}, {}
for s in range(END):
    for v in voters(s) if s else '':
        assert v in awake(s - 1)
        held, votes, ok = locked(v, s), seen(v, s - 1), allowed(v, s)
        assert '-' in ok and all(X in ok or X == '-' for X in held)
        head = top({'-'} | held | {C for C in ok if majority(votes, C) and all(one(C, X) for X in held)})
        assert head in ok
        block, parent = PROPOSED.get((s, v), (None, None))
        assert block is None or parent == head
        vote[s, v] = block or head
    for v in awake(s):
        result[v, s] = top({'-'} | {C for C in BLOCKS if majority(seen(v, s), C)})
    for v in awake(s):
        assert {X for _, X in seen(v, s)} <= chains(v, s + 1), 'a node knows the chains it saw a vote for'
        confirmed[v, s] = {C for C in BLOCKS if le(C, result[v, s]) and all(one(C, X) for X in locked(v, s + 1))}
    if s >= G: assert seen('c', s) == {('c', vote[s, 'c'])}, 'the slot is good'

for b in BLOCKS:   # the rules of finality, and honest votes come from locks and are signed before they are known
    assert all(any(le(T, b) and HEIGHT[T] == h and 2 * 3 <= 3 * len({x for x, i, U in LEAVING[b] if (i, U) == (h, T)})
                   for T in BLOCKS) for h in range(1, HEIGHT[b]))
    assert all(HEIGHT[a] <= HEIGHT[b] for a in UP[b])
    for v in 'abc':
        for s in range(END):
            assert chains(v, s) <= chains(v, s + 1) and all(a in chains(v, s) for c in chains(v, s) for a in UP[c])
            if b in chains(v, s): assert all(any(T in locked(x, t) for t in range(s)) for x, _, T in LEAVING[b])

d = 2 * K - 2
assert 'y' in confirmed['c', G + d] and 'y' in confirmed['c', 13]
assert all('y' not in confirmed['c', s] for s in range(14, END)) and 'x1' in confirmed['c', 15]
print(f"All rules hold. c confirms y in slot {G + d}, {d} slots after the last bad one, and x1 in slot 15.")
