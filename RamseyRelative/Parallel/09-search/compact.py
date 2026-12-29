"""Generate a signed two-shore example with K2 forced in every orientation.

Start from two guarded modules. Identify the four contacts with
equal-colour spokes pairwise across the two copies.
The explicit cross table below is input data, not a cap claim.
"""
from itertools import product

# Extra bare neighbours in the second module (shared centres omitted).
CROSS = {
    7: (42, 43, 54, 57),
    8: (36, 37, 44, 52, 57),
    9: (36, 37, 44, 52, 57),
    10: (45, 46, 49, 56, 58),
    12: (39, 40, 41, 48, 57, 58),
    13: (39, 40, 41, 48, 57, 58),
    14: (39, 40, 47, 56),
    16: (35, 45, 46, 50, 56, 59),
    17: (35, 45, 46, 50, 56, 59),
    19: (36, 37, 51, 55, 59),
    20: (38, 42, 43, 53, 55, 59),
    21: (38, 42, 43, 53, 55, 59),
    22: (39, 40, 49, 55, 58),
    23: (41, 51, 53, 55, 58),
    24: (42, 43, 51, 55, 58),
    25: (38, 48, 49, 55, 58),
    26: (44, 47, 50),
    27: (36, 37, 54),
    28: (45, 46, 47, 56),
    29: (35, 52, 54, 56),
    30: (42, 43, 44, 45, 46, 55, 56, 57, 58, 59),
    31: (38, 39, 40, 41, 47, 48, 55, 56, 57, 58, 59),
    32: (35, 36, 37, 39, 40, 55, 56, 57, 58, 59),
    33: (41, 42, 43, 51, 52, 53, 54, 55, 56, 57, 58, 59),
    34: (35, 44, 45, 46, 49, 50, 55, 56, 57, 58, 59),
}


def compact(bridge=False):
    """Return the cap-23 host. The optional 63rd point connects both exteriors."""
    edges = {}

    def edge(x, y, s=-1):
        key = min(x, y), max(x, y)
        if x == y or edges.setdefault(key, s) != s:
            raise ValueError((key, s))

    bits = range(2)
    shores = [[2, 3], [4, 5]]
    edge(0, 1)
    for i, j in product(bits, repeat=2):
        edge(0, shores[i][j], i)
        edge(2+i, 4+j, 1 ^ i ^ j)

    fresh = iter(range(6, 60))
    common = {}
    for d in bits:
        a, c = shores[d], shores[1-d]
        h = {}
        for s, i, j in product(bits, bits, range(4)):
            if j < 2 and s == i ^ j:
                if d == 0:
                    common[i, j] = next(fresh)
                x = common[i, j] if d == 0 else common[j, i]
            else:
                x = next(fresh)
            h[s, i, j] = x
            edge(x, a[i], s)
            if j < 2:
                edge(x, c[j], i ^ j)

        for i, j in product(bits, range(4)):
            edge(h[0, i, j], h[1, 1-i, 1-j if j < 2 else j])
        for s, j in product(bits, repeat=2):
            edge(h[s, 0, j], h[s, 1, j], 1-s)

        for i, j, k in product(bits, range(4), range(4)):
            if max(j, k) >= 2:
                edge(h[0, i, j], h[1, i, k], 0)
        # Two guards for each (i, s). Each covers several mixed pairs.
        for i, s, _ in product(bits, repeat=3):
            w = next(fresh)
            edge(w, a[1-i])
            for t, j in product(bits, range(4)):
                if t == s or j >= 2:
                    edge(w, h[t, i, j], 1-t)
        for j in range(5):
            edge(next(fresh), a[j % 2])
    for x, row in CROSS.items():
        for y in row:
            edge(x, y)
    edge(60, 61)
    if bridge:
        for x in (16, 26, 55, 60):
            edge(x, 62)
    n = 63 if bridge else 62
    return dict(n=n, cap=23, root=0, terminal=list(range(n)),
                edges=[list(e) for e in sorted(edges)],
                sign=[[x, y, s] for (x, y), s in sorted(edges.items()) if s >= 0])
