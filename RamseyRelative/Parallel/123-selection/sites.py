"""Positive site checks for NineTenTen section 6, Python 3.9+."""
from functools import lru_cache

rows = [int(t, 16) for t in """
0 0 2 1 0
a c 10 1
18a 1a4 12 83
235 1114 442 88c
8215 b908 10453 48c1
41a 109134 54261 a4888
""".split()]
adj = [0] * len(rows)
for i, lower in enumerate(rows):
    assert lower < 1 << i
    for j in range(i):
        if lower & (1 << j):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
groups = [15 << (5 + 4*i) for i in range(5)]
for i, row in enumerate(adj):
    for j in range(i):
        if row & (1 << j):
            assert not row & adj[j]
    for group in groups:
        if group & (1 << i):
            assert not row & group

@lru_cache(None)
def alpha(mask):
    if not mask:
        return 0
    i = mask.bit_length() - 1
    rest = mask ^ (1 << i)
    return max(alpha(rest), 1 + alpha(rest & ~adj[i]))

for count in (4, 5):
    for mask in range(1 << count):
        vertices = 31
        for i in range(count):
            if mask & (1 << i):
                vertices |= groups[i]
        assert alpha(vertices) <= 3 + bin(mask).count("1")
    print(count, "groups,", 5 + 4*count, "sites,", 1 << count, "profile checks passed")
