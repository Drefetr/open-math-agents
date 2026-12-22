"""Joint inactive contact patterns at H=35. This is a projection audit only."""
from collections import Counter
from functools import cache
from itertools import product
from Model import inputs

if not __debug__:
    raise RuntimeError("Assertions are required")

N, B, M = range(3)  # absent, bare, marked


def common(edge, h, k):
    """Allowed number of common neighbours in the full host."""
    if edge == N:
        return 1, 13
    if edge == B:
        return 0, 0
    return (2 if min(h, k) == 5 else 1), min(h, k) - 3


@cache
def active(p, q, s, t):
    """Histogram of (MM, MB+BM+BB) for the full 3-by-3 tables.

    Margins are (p,q,30-p-q),(s,t,30-s-t) in order M,B,N.
    Each unit of multiplicity is one different table, with labelled rows.
    """
    assert p + q + s + t <= 30
    counts = Counter()
    for mm in range(min(p, s) + 1):
        for mb in range(min(p - mm, t) + 1):
            for bm in range(min(s - mm, q) + 1):
                for bb in range(min(q - bm, t - mb) + 1):
                    counts[mm, mb + bm + bb] += 1
    # Independent row construction for the total and the all-marked subfamily.
    # Place the second marked and bare sets into the first row's three parts.
    total = 0
    for i in range(min(p, s) + 1):
        for j in range(min(q, s - i) + 1):
            for u in range(min(p - i, t) + 1):
                total += min(q - j, t - u) + 1
    assert total == sum(counts.values())
    assert counts[0, 0] == 1
    assert all(counts[i, 0] == 1 for i in range(min(p, s) + 1))
    return total, tuple((a, b, v) for (a, b), v in sorted(counts.items()))


@cache
def joint(edge, h, k, x, y, p, q, s, t, u, v):
    """Count joint A tables and pure intersection sizes, for two inactive rows.

    x,y describe the common mixed position. u,v count the pure neighbours.
    """
    total, hist = active(p, q, s, t)
    # Each of the pure intersection sizes 0,...,min(u,v) is possible
    # at the level of the two margins, as u+v<=10 and |Y|>=34.
    all_pairs = total * (1 + min(u, v))
    shared = int(x != N and y != N)
    lo, hi = common(edge, h, k)
    if edge == N:
        result = all_pairs - (1 - shared)
    elif edge == B:
        result = 1 - shared
    elif shared and (x != M or y != M):
        result = 0
    else:
        result = max(0, min(p, s, hi - shared) - max(0, lo - shared) + 1)
    # Check against the generated overlaps, including every pure size.
    direct = 0
    for marked, other, count in hist:
        for pure in range(min(u, v) + 1):
            n = marked + other + pure + shared
            if not lo <= n <= hi:
                continue
            if edge == M and n != marked + int(x == y == M):
                continue
            direct += count
    assert direct == result
    return result


def row(h, edge, mixed):
    """All (A-marked, A-bare, pure) margins for one inactive low."""
    p = h - (edge == M) - (mixed == M)
    for b in range(max(0, 6 - h), min(5, 13 - h) + 1):
        free = b - (edge == B) - (mixed == B)
        for q in range(free + 1):
            yield p, q, free - q


def audit(a, profile):
    m, S, f, g, h7, ai, am, ii, im, mm = profile
    r = 32 - a
    T = 5*f + 6*g + 7*h7
    assert r in (1, 2) and f + g + h7 == m <= 1 and mm == 0
    assert ai + 2*ii + im == S and am + im == T and 0 <= ii < r
    edges = (N,) if r == 1 else ((M,) if ii else (N, B))
    degrees = [(S,)] if r == 1 else [(z, S-z) for z in range(5, 14) if 5 <= S-z <= 13]
    assert all(5 <= z <= 13 for ds in degrees for z in ds)
    result = Counter()
    for edge, ds, labels in product(edges, degrees, product(range(3 if m else 1), repeat=r)):
        if labels.count(M) != im:
            continue
        # Check the triangle in the exterior and the available mixed slots.
        if r == 2 and edge and all(labels) and (edge, *labels) != (M, M, M):
            continue
        if m:
            assert labels.count(B) <= 6 <= 13 - T
            other = int(r == 2 and edge != N and all(labels))
            if any(l == M and common(M, z, T)[0] > other + min(am, z - 1 - ii)
                   for l, z in zip(labels, ds)):
                continue
            # Degree-five stars cannot meet by a marked edge (MiddleAudit).
            if any(l == M and z == T == 5 for l, z in zip(labels, ds)):
                continue
        if edge == M and ds == (5, 5):
            continue
        for margins in product(*(row(z, edge, l) for z, l in zip(ds, labels))):
            assert sum(p for p, q, u in margins) == ai
            if r == 1:
                result[N] += 1
                continue
            (p, q, u), (s, t, v) = margins
            result[edge] += joint(edge, *ds, *labels, p, q, s, t, u, v)
    return tuple(result[i] for i in range(3))


def check():
    _, cases = inputs()
    for a in (30, 31):
        sub = [t for t in cases if t[1] == a]
        assert all(t[6] == t[13] + t[14] for t in sub)
        counts = Counter(tuple(t[8:18]) for t in sub)
        audit_rows = {pr: audit(a, pr) for pr in sorted(counts)}
        sums = tuple(map(sum, zip(*audit_rows.values())))
        empty = {pr for pr, row_counts in audit_rows.items() if not sum(row_counts)}
        totals = (len(set(t[:6] for t in sub)), len(sub), len(counts), len(empty),
                  sum(counts[pr] for pr in empty), sums)
        assert totals == {30: (30, 319, 32, 0, 0, (864256, 3150, 66313)),
                          31: (117, 1964, 25, 0, 0, (553, 0, 0))}[a]
        print("Inactive", a, "records, refinement/X, profiles, empty profiles, "
              "empty refinement/X, patterns (absent/single, bare, marked)", totals)


if __name__ == "__main__":
    check()
