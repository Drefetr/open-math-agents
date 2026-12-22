"""Cross-check the local finite computations by enumerating colourings directly."""
from itertools import product
from triangleNine import L, bits, forbidden, projections


def direct(g, x, y):
    a = sorted(g[x] - {y})
    b = sorted(g[y] - {x})
    c = sorted(set(range(len(g))) - set(a + b) - {x, y})
    order = a + b + c
    edges = [(j, i) for i, u in enumerate(order) for j, v in enumerate(order) if j < i and u in g[v]]
    all_colors = (1 << (1 << len(edges))) - 1
    cond = []
    for j in range(len(edges)):
        ones = sum(1 << m for m in range(1 << len(edges)) if m >> j & 1)
        cond.append((all_colors ^ ones, ones))
    masks = [0] * (1 << len(edges))
    # Start with each spoke string and filter base colourings, reversing the main computation.
    for u in range(1 << len(order)):
        allowed = all_colors
        for k, (i, j) in enumerate(edges):
            if (u >> i & 1) == (u >> j & 1):
                allowed &= cond[k][1 - (u >> i & 1)]
        bit = 1 << (u % (1 << (len(a) + len(b))))
        for z in bits(allowed):
            masks[z] |= bit
    nonzero = set(masks) - {0}
    return {x for x in nonzero if not any(x != y and x & y == y for y in nonzero)}


def edge_table(e):
    return {(r, s): {i for i in [0, 1] if not any((r >> j & 1) == (s >> j & 1) == i
                                                 for j in range(e))}
            for r in range(1 << e) for s in range(1 << e)}


def brute(a, b, c):
    A, B, C = map(edge_table, [a, b, c])
    for v in range(1 << (a + c)):
        for x in range(1 << (a + b)):
            bad = 0
            for y in range(1 << (b + c)):
                if not any(i != j or j != k for i in A[v % (1 << a), x % (1 << a)]
                           for j in B[x >> a, y % (1 << b)] for k in C[v >> a, y >> b]):
                    bad |= 1 << y
            assert forbidden(1 << v, 1 << x, a, b, c) == bad


for a, b, c in product(range(1, 4), range(1, 3), range(1, 4)):
    brute(a, b, c)
print('All edge masks checked')
count = 0
for g in L:
    if max(map(len, g)) > 4:
        continue
    for x, N in enumerate(g):
        for y in N:
            if y < x and len(g) > 8:
                continue
            assert direct(g, x, y) == set(projections(g, x, y))
            count += 1
assert count == 836
print('All corner projections checked', count)
