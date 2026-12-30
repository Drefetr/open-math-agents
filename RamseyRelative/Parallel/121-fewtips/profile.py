"""Replay the fifteen-site bounds used in README sections 6 and 8. Python 3.10+."""
from itertools import product

# Twenty section 1, bit i denotes site i.
adj = [10770, 17697, 6472, 26244, 16833, 706, 9268, 6200,
       8214, 4137, 4170, 16517, 1668, 329, 2074]
groups = [192, 52, 3840, 28672, 9]  # A, B, H, Q', P


def independent(mask):
    return all(not (mask & row) for i, row in enumerate(adj) if mask >> i & 1)


for i, row in enumerate(adj):
    assert row < 1 << 15 and not (row >> i & 1)
    assert all((row >> j & 1) == (other >> i & 1)
               for j, other in enumerate(adj))
    assert independent(row)
assert all(independent(group) for group in groups)
assert sum(group.bit_count() for group in groups) == 14
assert sum(groups) == (1 << 15) - 3
lists = [mask for mask in range(1 << 15) if independent(mask)]
tight = 0
for hits in product((0, 1), repeat=5):
    a, b, h, q, p = hits
    blocked = sum(group * hit for group, hit in zip(groups, hits))
    best = max(mask.bit_count() for mask in lists if not mask & blocked)
    if not h:
        bound = 4 if q else 6 - a - b
    else:
        bound = 3 if q or (b and (a or p)) else 4
    assert best <= bound, (hits, best, bound)
    tight += best == bound
print(f"{len(lists)} independent lists, 32 hit patterns, {tight} tight")

# Surrogates section 2. Build the graph from body-neighbour masks.
rows = [1, 6, 26, 42, 6, 17, 37, 40, 21, 25, 26, 36]
parts = [15 << k for k in (6, 10, 14)]
graph = [1 << (i ^ 1) for i in range(6)] + rows.copy()
for i, row in enumerate(rows):
    for j in range(6):
        if row >> j & 1:
            graph[j] |= 1 << (6 + i)
    for j, other in enumerate(rows):
        if i // 4 != j // 4 and not row & other:
            graph[6 + i] |= 1 << (6 + j)

for i, row in enumerate(graph):
    assert not row >> i & 1
    for j, other in enumerate(graph):
        assert (row >> j & 1) == (other >> i & 1)
        if row >> j & 1:
            assert not row & other
for part in parts:
    assert all(not row & part for i, row in enumerate(graph) if part >> i & 1)

best = [0] * 8
for mask in range(1 << 18):
    if any(row & mask for i, row in enumerate(graph) if mask >> i & 1):
        continue
    for allowed in range(8):
        if all(allowed >> j & 1 or not mask & p for j, p in enumerate(parts)):
            best[allowed] = max(best[allowed], mask.bit_count())
assert best == [3 + i.bit_count() for i in range(8)]
print("18 sites, maxima by allowed groups:", *best)
