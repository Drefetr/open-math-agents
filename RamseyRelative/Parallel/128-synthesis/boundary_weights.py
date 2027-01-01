"""BoundaryWeights finite regressions. All costs use integer units."""
from itertools import combinations
from random import Random
from record_splits import e, pairs, conflicts, safe, rank, subsets
from omission_schedule import maxima, independent

rng = Random(151)


def boundary():
    # Odd cycles have all the required individual edge swaps.
    # Use actual deletion thresholds rather than an asymptotic bound.
    total = 0
    for n in (5, 7, 9):
        v = set(range(n))
        g = {e(i, (i+1) % n) for i in v}
        tops = maxima(v, g)
        c = len(tops[0])
        assert all(any(a ^ b == edge for a in tops for b in tops)
                   for edge in g)
        b = [max(c-rank(v-z, g) for z in combinations_as_sets(v, i))
             for i in range(n+1)]
        for _ in range(50):
            w = [rng.randrange(7) for i in v]
            lo, *_, hi = sorted(sum(w[x] for x in f) for f in tops)
            r = hi-lo
            integral = 0
            for z in range(max(w)-r):
                u = {i for i in v if w[i] > z}
                k = b[len(u)]
                assert rank({i for i in v if w[i] > z+r}, g) <= k
                integral += k
            assert hi <= c*r+integral
            total += 1
    print("boundary profiles", total)


def combinations_as_sets(v, i):
    return (set(a) for a in combinations(v, i))


def witnesses():
    # Test all eligible response pairs on two disjoint triangles
    # with zero, one or two extra spokes between them (externally
    # supported if needed). Freeze only the original triangles here.
    count = 0
    v = set(range(6))
    for cross in (set(), {e(0, 3)}, {e(0, 3), e(1, 3)}):
        g = set(pairs({0, 1, 2})) | set(pairs({3, 4, 5})) | cross
        # Give each isolated edge in the triangle system an outside tip.
        for i, edge in enumerate(conflicts(v, g)):
            if len(edge) == 2:
                g.update(e(x, 6+i) for x in edge)
        bad = {q for q in conflicts(set().union(*g), g) if q <= v}
        assert all(len(q) == 3 for q in bad)
        f = [a for a in subsets(v) if safe(a, bad)]
        for x, y in combinations(v, 2):
            if e(x, y) in g:
                continue
            for a in f:
                if x in a:
                    continue
                for b in f:
                    if y in b:
                        continue
                    z = (v-a-{x}) | (v-b-{y})
                    assert safe(v-z, bad)
                    count += 1
    # Adjacent pivots would invalidate the common-cover conclusion.
    g = {e(0, 1)} | {e(i, j) for i in (0, 1) for j in (2, 3, 4)}
    bad = conflicts(set(range(5)), g)
    assert all(safe(set(range(5))-{i}, bad) for i in (0, 1))
    assert bad
    print("nonadjacent witness pairs", count)


def replacement():
    # A pair of disjoint triangles actually admits the two-row descent.
    # Each exterior maximum after deleting 0,3 hits both rows.
    v = set(range(6))
    g = set(pairs({0, 1, 2})) | set(pairs({3, 4, 5}))
    c = rank(v, conflicts(v, g))
    a, b = {1, 4}, {2, 5}
    assert independent(a, g) and independent(b, g)
    w = v-{0, 3}
    out = {q for q in g if q <= w} | {e(0, 3)}
    out |= {e(0, i) for i in a} | {e(3, i) for i in b}
    assert conflicts(v, out) == out
    assert rank(v, out) <= c
    print("two-site descent", c, rank(v, out))


def scalar():
    # Integer cross-products for (10). For the lower envelope kappa,
    # x >= kappa iff x >= 2 and x^2-3x+1 >= 0.
    count = 0
    for _ in range(10000):
        d = 10000
        s = rng.randrange(d, 3*d)
        l = rng.randrange(s, 4*d)
        p = max(l, 2*(l-s))
        if d*p+2*d*s > 2*s*p:
            continue
        x = max(d+l, 2*s)
        assert x >= 2*d and x*x-3*x*d+d*d >= 0
        count += 1
    assert count > 0
    print("scalar samples", count)


if __name__ == "__main__":
    boundary()
    witnesses()
    replacement()
    scalar()
