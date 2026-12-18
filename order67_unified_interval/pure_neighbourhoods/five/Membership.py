"""Generate the simultaneous membership inequalities. See README.md.
Masks 0..(2**s-1) label patterns. Every vector counts vertices outside S.
"""
from itertools import combinations
from FivePatterns import maximal

# k = 13-t. None means no numerical bound is used.
F = (0, 1, 3, 4, 7, 9, 12, 14, 18)
RESIDUAL = {5: 33, 6: 27, 7: 22, 8: 17, 9: 13, 10: 8, 11: 5, 12: 2, 13: 0}


def active_cap(t, bare, m=0):
    """Upper size of the active part of a residual of size at least m.
    'bare' bounds its internal ambient bare edge count.
    """
    k = 13-t
    if k >= len(F):
        return 67
    bound = F[k]+bare
    if k == 8 and bare >= 2:
        bound -= 1  # 18+bare would exceed 19 and leave 18 bare-free vertices
    if k in (6, 7):
        bound = min(bound, F[k]+max(0, bare-1))
    if m > {8: 19, 7: 15, 6: 12}.get(k, 67):
        bound = min(bound, F[k]+bare-1)
    return bound


def supports(s):
    """Return (set of columns, upper bound) for each intersecting family."""
    for u in range(1, 1 << s):
        for family in maximal(u):
            yield family, 13-s+u.bit_count()


def residuals(s):
    """For ALL T return (mask, number of surviving roots, surviving columns)."""
    for t in range(1, 1 << s):
        yield t, s-t.bit_count(), tuple(j for j in range(1 << s) if not j & t)


def small_supports(s):
    for u in range(1, 1 << s):
        if u.bit_count() <= 5:
            for family in maximal(u):
                yield family, 13-s+u.bit_count()


def violations(c, active, bare):
    """Necessary tests for independent pure roots with each degree >=10.
    An empty result says nothing about realisability.
    """
    s = len(c).bit_length()-1
    if not (5 <= s <= 8 and len(c) == len(active) == 1 << s and
            all(0 <= a <= v for a, v in zip(active, c)) and sum(c) == 67-s
            and bare >= 0):
        raise ValueError("invalid population dimensions or counts")
    q = [sum(c[j] for j in range(1 << s) if j >> i & 1) for i in range(s)]
    if min(q) < 10 or max(q) > 13:
        yield "degree", q
    for i, j in combinations(range(s), 2):
        if not any(c[u] and u >> i & 1 and u >> j & 1 for u in range(1 << s)):
            yield "diameter", i, j
    # Larger supports use many maximal families. The intersection tests
    # here only expand sizes through five. They stay valid for every s.
    for f, limit in (supports(s) if s <= 5 else small_supports(s)):
        if sum(c[j] for j in f) > limit:
            yield "intersecting", f
    for mask, r, columns in residuals(s):
        t = s-r
        m = r+sum(c[j] for j in columns)
        a = sum(active[j] for j in columns)
        if a > active_cap(t, bare, m):
            yield "active", mask
        if t == 5:
            degrees = [d for i, d in enumerate(q) if mask >> i & 1]
            if sum(degrees) < 55:
                continue
            if m == 33 and (max(degrees) == 13 or sum(degrees) >= 58):
                yield "five", mask
        if m > RESIDUAL.get(t, 67):
            yield "residual", mask


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(list(supports(5))) == 206
    for s in range(5, 9):
        rows = list(residuals(s))
        assert len(rows) == (1 << s)-1
        for mask, r, columns in rows:
            assert len(columns) == 1 << r
            assert len(set(columns)) == len(columns)
            assert all(not j & mask for j in columns)
        print("roots", s, "nonempty masks", len(rows))
    for t in (5, 6, 7):
        print("H=42 t", t, [25-active_cap(t,b) for b in range(8,-1,-1)])
    for t, m, expected in [(5, 0, (5,5,6)), (5, 20, (5,6,7)),
                           (6, 0, (9,10,10)), (6, 16, (9,10,11)),
                           (7, 0, (11,12,12)), (7, 13, (11,12,13))]:
        hits = tuple(24-active_cap(t, b, m) for b in (2,1,0))
        assert hits == expected
        print("t", t, "m >=", m, "active hits", hits)


if __name__ == "__main__":
    replay()
