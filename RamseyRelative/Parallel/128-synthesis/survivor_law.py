"""Exact finite regressions for SurvivorLaw. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from record_splits import conflicts, e, pairs, rank, safe, subsets


def product_law(weights, b):
    raw = {frozenset(y): prod(weights[i] for i in y)
           for y in combinations(range(len(weights)), b)}
    return {y: Q(a, sum(raw.values())) for y, a in raw.items() if a}


def sampling():
    tests = 0
    for weights in ([1, 1, 1, 2, 0], [2, 5, 1, 11, 4, 3], [1]*7):
        ground = set(range(len(weights)))
        for b in range(1, len(weights)):
            law = product_law(weights, b)
            x = {i: sum(prob for y, prob in law.items() if i in y)
                 for i in ground}
            for d in subsets(ground):
                for t in (Q(0), Q(1, 3), Q(3, 4)):
                    lhs = sum(prob*t**len(y & d) for y, prob in law.items())
                    assert lhs <= prod(1-(1-t)*x[i] for i in d)
                    tests += 1
    print("exact product bounds", tests)


def equilibrium():
    # Index 4 is never deleted. Each pair containing index 3 has twice
    # the mass of any specified pair of light indices.
    law = product_law([1, 1, 1, 2, 0], 2)
    ground = set(range(5))
    r = {}
    for y in law:
        if 3 in y:
            other = next(iter(y-{3}))
            r[y] = {(other+1) % 3}
        else:
            r[y] = {0, 1, 2, 3}-y
        assert r[y] and not r[y] & y
    p = [sum(prob for y, prob in law.items() if i in r[y]) for i in ground]
    x = [sum(prob for y, prob in law.items() if i in y) for i in ground]
    assert p == [Q(1, 3)]*4+[0]
    assert x == [Q(4, 9)]*3+[Q(2, 3), 0]
    w = {i for i in ground if p[i] == max(p)}
    assert all(y <= w for y in law)
    assert sum(prob*sum(x[i] for i in r[y]) for y, prob in law.items()) == 2*max(p)
    print("asymmetric deletion, tied responses", x, p)


def restoration():
    # Three triangle blocks and two bare edges. Test the rank premise
    # directly, without assuming this small host is extremal.
    v = set(range(13))
    g = {p for i in (0, 3, 6) for p in pairs({i, i+1, i+2})}
    g |= {e(9, 10), e(11, 12)}
    c = rank(v, conflicts(v, g))
    assert c == 8
    opened = {0}
    rows = ({1, 3}, {2, 6})
    z = opened.union(*rows)
    old = v-z
    k = 6
    sites = [set(range(13+i*k, 13+(i+1)*k)) for i in (0, 1)]
    output = {p for p in g if not p & opened}
    output |= {e(x, y) for x in sites[0] for y in sites[1]}
    for row, side in zip(rows, sites):
        output |= {e(x, y) for x in side for y in row}
    new = conflicts((v-opened).union(*sites), output)
    count = 0
    for y in combinations(old, 2):
        rem = old-set(y)
        bad = conflicts(rem, g)
        assert rank(rem, bad) >= c-k+1
        for take in combinations(rem, c-k+1):
            r = set(take)
            if safe(r, bad):
                assert safe(r, conflicts(v, g))
                for side in sites:
                    assert safe(r | side, new) and len(r | side) == c+1
                    count += 1
    print("whole-side restorations", count)


if __name__ == "__main__":
    sampling()
    equilibrium()
    restoration()
