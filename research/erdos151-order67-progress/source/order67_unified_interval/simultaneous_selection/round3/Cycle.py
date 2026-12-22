"""Supplement to Three.py for the six-crossing budget. See Cycle.md."""
from functools import cache
from itertools import combinations_with_replacement, product

from Layer import reprice
from Simultaneous import costs, effective


def bipartite(M, tri):
    # The exterior conflict graph admits a complementary assignment.
    for v, z, c in M.cols:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            c.update(costs(tri, 31, 18, f, b, d - b, r, j, s))
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)


@cache
def cycle_cost(f, b, h, r, j):
    q = h - j
    records = []
    if f and q != 5:
        full, outer = effective(31, f, b, h, r, j, 0, 18)
        records.append((3 * full, 3 * outer, 0))
    elif f:
        assert h == 13 and b == 0 and j == 8
        for t in combinations_with_replacement(range(4), 3):
            if sum(t) > 7:
                continue
            totals = map(sum, zip(*(effective(31, 1, b+i, 8, r, j, 0, 18) for i in t)))
            records.append((*totals, sum(t)))
    else:
        for t in combinations_with_replacement(range(q+1), 3):
            if sum(t) != q:
                continue
            totals = map(sum, zip(*(effective(31, 0, b, h, r, j, i, 18) for i in t)))
            records.append((*totals, 0))
            if j and q >= 2:
                for bits in product(range(2), repeat=3):
                    totals = map(sum, zip(*(effective(31, 0, b+l, h-1, r+l, j-1, i, 18)
                                            for i, l in zip(t, bits))))
                    records.append((*totals, -sum(bits)))
    return {('c5', i, p): max(v[i]+v[2]*p for v in records)
            for i, p in [(0, 0), (0, 2800), (1, 1000)]}


def cycle(M):
    reprice(M, M.cols, 0, 0)
    old, M.cols = M.cols, []
    M.rhs.update(g5=1, ext5=5)
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if f and (h-j not in (0, 1, 5) or 13-d > 1 or (h-j == 5 and k > 6)):
                continue
            if not f and j > 2:
                continue
            c['g5'] = int(f and h-j == 5)
            c['ext5'] = int(not f and j > 0 and h-j >= 2)
            c.update(cycle_cost(f, b, h, r, j))
        M.add(v, z, c)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _, _, c in M.cols)), key=str)
