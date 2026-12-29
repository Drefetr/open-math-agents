"""Replay the projection certificate from the 13-cycle and its step-five chords."""
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('run without -O')
data = json.loads(Path(sys.argv[1]).read_text())
assert set(data) == {'tops', 'accepted', 'rejected', 'pairs', 'losses'}
V = range(13)
masks = range(1 << 13)
edge_masks = [(1 << x) | (1 << ((x + step) % 13)) for x in V for step in [1, 5]]
assert len(set(edge_masks)) == 26
E = [frozenset(e for e in edge_masks if e & a == e) for a in masks]
S = sum(e ^ 1 for e in E[-1] if e & 1)
assert S.bit_count() == 4 and not E[S]
assert all(any((p ^ (1 << i)) in edge_masks and (q ^ (1 << i)) in edge_masks
               for i in V)
           for p in (1 << j for j in V) for q in (1 << j for j in V)
           if (p | q) not in edge_masks)
alpha = max(a.bit_count() for a in masks if not E[a])
assert alpha == 4
tops = {a for a in masks if a.bit_count() == 4 and not E[a]}
assert sorted(data['tops']) == sorted(tops)
outer = {t for t in tops if not t & 1}
inner = tops - outer
assert all(t & S for t in outer)
single = {t for t in outer if (t & S).bit_count() == 1}
assert all(any(t & b == 0 for t in single) for b in masks if b.bit_count() <= 2)
print('alpha, tops, avoiding 0, containing 0, single', alpha, len(tops),
      len(outer), len(inner), len(single))

# Every cheap mask is covered once, by a transversal or an explicit miss.
good = set(data['accepted'])
assert len(good) == len(data['accepted'])
seen = good.copy()
for a, missed in data['rejected']:
    assert a not in seen and missed in outer and not a & missed
    seen.add(a)
assert seen == {a for a in masks if len(E[a]) <= 3}
for a in good:
    assert all(a & t for t in outer)
    assert (a & ~S).bit_count() <= len(E[a])
print('all masks, cheap, accepted, rejected', len(masks), len(seen),
      len(good), len(data['rejected']))

# Verify the witnesses, then independently require the entire ordered domain.
witnesses = set()
for a, b, t in data['pairs']:
    assert (a, b) not in witnesses and t in inner and not (a | b) & t
    witnesses.update([(a, b), (b, a)])
assert witnesses == {(a, b) for a in good for b in good if len(E[a] | E[b]) <= 3}
print('compatible pairs including repetitions, unordered and ordered',
      len(data['pairs']), len(witnesses))

# Mark the single-layer indices still reachable, then take the complement.
losses = {}
exceptions = []
for b, lost in data['losses']:
    assert b not in losses
    reached = 0
    for t in single:
        if not t & b:
            reached |= t & S
    assert lost == S ^ reached
    losses[b] = lost
    if lost.bit_count() > b.bit_count():
        assert b.bit_count() == 3 and lost == S and not b & (S | 1)
        for a in good:
            if not a & ~S & ~b and (a & ~S).bit_count() == len(E[a]):
                assert len(E[a]) <= 1
        exceptions.append([i for i in V if b >> i & 1])
assert set(losses) == {b for b in masks if b.bit_count() <= 3}
print('small sets and exceptional sets', len(losses), sorted(exceptions))

star = sum(1 << i for i in (0, 1, 2, 6, 9))
assert E[star] == {e for e in edge_masks if e & 2}
assert len(E[star]) == 4 and all(t & star for t in tops)
print('star transversal, degree', len(E[star]))
