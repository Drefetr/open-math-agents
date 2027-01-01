"""Finite checks of SampledRows. No Ramsey-number search."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, perm, log, sqrt

from heavy_wiring import graph
from contact_tables import subs


def moments():
    g = graph(6, [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5)])
    rows = [s for s in subs(set(g)) if s and all(not g[x] & s for x in s)]
    rows += rows[:3]
    n = len(rows)
    v = {x: F(sum(x in s for s in rows), n) for x in g}
    for p in (2, 3, 4):
        Q, D, E = Counter(), Counter(), Counter()
        for tup in product(rows, repeat=p):
            counts = Counter(x for s in tup for x in s)
            R = {x for x in counts if counts[x] >= 2}
            Q.update(R)
            D.update((x, y) for x in R for y in g[x] if y in counts)
            E.update(combinations(sorted(R), 2))
        for x in g:
            assert F(Q[x], n**p) <= comb(p, 2)*v[x]**2
            for y in g[x]:
                assert F(D[x, y], n**p) <= perm(p, 3)*v[x]**2*v[y]/2
        for x, y in combinations(g, 2):
            z = F(sum({x, y} <= s for s in rows), n)
            u = v[x]*v[y]
            assert F(E[x, y], n**p) <= (comb(p, 2)*z*z +
                                        perm(p, 3)*z*u + perm(p, 4)*u*u/4)
        print("draws", p, "lists", n**p)


def traces():
    # Three blocks of four, a=1. Compute every avoidance optimum by
    # propagating the exact-trace losses through the subset lattice.
    full = (1 << 12)-1
    rows = [full ^ (15 << i) for i in (0, 4, 8)]
    loss = lambda S: max(0, 2-min((S & I).bit_count() for I in rows))
    best = [loss(S) for S in range(full+1)]
    for i in range(12):
        for S in range(full+1):
            if S >> i & 1:
                best[S] = min(best[S], best[S ^ (1 << i)])
    positive = [U for U in range(full+1) if best[full ^ U]]
    assert all(best[S] == loss(S) for S in range(full+1))
    assert all(best[full ^ I] == 2 for I in rows)
    assert all(not best[U] for U in positive)
    print("positive rows", len(positive))


def blocks(L, p):
    half = L//2
    pairs = list(combinations(range(L), 2))

    def partner(i, j):
        if j < half:
            return i+half, j+half
        if i >= half:
            return i-half, j-half
        return i ^ 1, j ^ 1

    both = 0
    for e in pairs:
        f = partner(*e)
        assert not set(e) & set(f) and partner(*f) == e
    for sample in combinations(range(L), p):
        repeats = set(combinations(sample, 2))
        both += sum(partner(*e) in repeats for e in repeats)
    assert F(both, comb(L, p)) == len(pairs)*F(perm(p, 4), perm(L, 4))


if __name__ == "__main__":
    moments()
    traces()
    blocks(12, 5)
    for p in (3, 4, 10, 100, 1000):
        L, a = 4*p*p, 10**18*p**6
        t = p+4*comb(p, 2)
        assert sqrt(a)/(16*t) >= 1024*log(t*a)
        assert 4*4*a*(comb(L, 2)//2)*F(perm(p, 4), perm(L, 4)) <= F(a, 4)
    print("block involution, simultaneous incidence and prices passed")
