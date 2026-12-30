"""Exact positive check for Double.md. Python 3.10+, no dependencies."""
from collections import Counter

adj = (10770, 17697, 6472, 26244, 16833, 706, 9268, 6200,
       8214, 4137, 4170, 16517, 1668, 329, 2074)
groups = (192, 52, 3840, 28672, 9, 20480)  # E, B, H, Q, P, S
full = (1 << 15) - 1


def independent(mask):
    return all(not (mask >> i & 1 and mask & row)
               for i, row in enumerate(adj))


for i, row in enumerate(adj):
    assert row <= full and not (row >> i & 1)
    assert independent(row)
    for j, other in enumerate(adj):
        assert (row >> j & 1) == (other >> i & 1)
for j, g in enumerate(groups):
    assert independent(g)
    for k, other in enumerate(groups[:j]):
        if (k, j) == (3, 5):
            assert other & g == g
        else:
            assert not other & g

lists = [s for s in range(full + 1) if independent(s)]
slack = Counter()
for hits in range(64):
    E, B, H, Q, P, S = bits = tuple((hits >> i) & 1 for i in range(6))
    forbidden = 0
    for bit, group in zip(bits, groups):
        if bit:
            forbidden |= group
    best = max(s.bit_count() for s in lists if not s & forbidden)
    if Q:
        restored = 4 - H
    elif H:
        restored = 3 + int(not B or not (E or P or S))
    else:
        restored = 4 + int(not B) + int(not E and not (P and S))
    assert best <= restored, (hits, best, restored)
    slack[restored - best] += 1
print("independent site sets", len(lists))
print("hit patterns", sum(slack.values()), "slack counts", sorted(slack.items()))
