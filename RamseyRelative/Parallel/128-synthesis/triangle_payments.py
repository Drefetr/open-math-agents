"""Exact regressions for TrianglePayments, standard library only."""
from fractions import Fraction as Q
from itertools import product, permutations
from record_splits import e, conflicts, safe, subsets


def tripartite(m):
    parts = [set(range(i*m, (i+1)*m)) for i in range(3)]
    v = set.union(*parts)
    g = {e(x, y) for a, b in permutations(parts, 2) for x in a for y in b}
    return parts, v, g


def responses():
    count = tight = 0
    for m in (2, 3):
        (a, b, d), v, g = tripartite(m)
        bad = conflicts(v, g)
        assert len(bad) == m**3
        tops = [a | b, a | d, b | d]
        site = len(v)
        for q in subsets(v):
            if not safe(q, bad):
                continue
            first = conflicts(v | {site}, g | {e(x, site) for x in q})
            for f in tops:
                if not safe(f | {site}, first):
                    continue
                joint = f & q
                second = conflicts(v | {site}, g | {e(x, site) for x in joint})
                for s in tops:
                    if not safe(s | {site}, second):
                        continue
                    assert not q & f & s
                    for y in subsets(v-q):
                        # In a complete tripartite graph a cover removes a part.
                        for w in ([1]*len(v), [1+(j*3) % 5 for j in sorted(v)]):
                            wt = lambda u: sum(w[j] for j in u)
                            tau = min(wt(y & h) for h in (a, b, d))
                            lhs = wt(q)+wt(f)+wt(s)
                            assert lhs <= 2*(wt(v)-tau)
                            count += 1
                            tight += bool(tau and q and lhs == 2*(wt(v)-tau))
        for l in range(1, m):
            y = set().union(*(set(sorted(h)[:l]) for h in (a, b, d)))
            q, f, s = (a | b)-y, a | d, b | d
            assert safe(q, conflicts(v-y, g))
            assert safe(f | {site}, conflicts(v | {site}, g | {e(x, site) for x in q}))
            assert safe(s | {site}, conflicts(v | {site}, g | {e(x, site) for x in f & q}))
            assert len(q)+len(f)+len(s) == 2*(len(v)-l)
    assert tight
    print("weighted response bills, nonempty tight cases", count, tight)


def compress():
    # Unit load on each vertex is optimal by summing the capacities.
    (a, b, d), v, g = tripartite(3)
    tri = sorted(conflicts(v, g), key=lambda t: sorted(t))
    n = len(v)
    mass = [Q(1, 9) for _ in tri]
    while sum(x > 0 for x in mass) > n:
        basis = {}
        for i, t in enumerate(tri):
            if not mass[i]:
                continue
            col = [Q(j in t) for j in range(n)]
            rel = [Q(j == i) for j in range(len(tri))]
            for j in range(n):
                if not col[j]:
                    continue
                if j not in basis:
                    basis[j] = ([x/col[j] for x in col], [x/col[j] for x in rel])
                    break
                u, w = basis[j]
                val = col[j]
                col = [x-val*y for x, y in zip(col, u)]
                rel = [x-val*y for x, y in zip(rel, w)]
            else:
                assert sum(rel) == 0
                step = min(x/y for x, y in zip(mass, rel) if y > 0)
                mass = [x-step*y for x, y in zip(mass, rel)]
                break
        else:
            raise AssertionError("expected a dependence")
        assert min(mass) >= 0
        assert all(sum(x for x, t in zip(mass, tri) if j in t) == 1 for j in v)
    for m in range(1, n+1):
        pick = sorted(zip(mass, tri), key=lambda p: -p[0])[:m]
        y = set().union(*(t for x, t in pick if x))
        tau = min(len(h & y) for h in (a, b, d))
        assert len(y) <= 3*m
        assert tau >= sum(x for x, _ in pick) >= Q(m, n)*sum(mass)
    print("packing support before and after", len(tri), sum(x > 0 for x in mass))


def rounding():
    # Midpoint quadrature is exact for these coordinate thresholds.
    n = 8
    trials = 0
    for coords in product(range(7), repeat=3):
        if sum(coords) < 6:
            continue
        hits = [0]*3
        for i in range(n):
            u = Q(2*i+1, 6*n)
            for t in permutations((u, Q(1, 3)+u, Q(2, 3)-2*u)):
                selected = [Q(a, 6) >= x for a, x in zip(coords, t)]
                assert any(selected)
                hits = [x+y for x, y in zip(hits, selected)]
        assert all(Q(x, 6*n) == min(1, Q(a, 4)) for x, a in zip(hits, coords))
        trials += 1
    print("fractional cover triples", trials)


if __name__ == "__main__":
    responses()
    compress()
    rounding()
