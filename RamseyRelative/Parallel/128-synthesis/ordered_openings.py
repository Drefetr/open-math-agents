"""Checks of the common cover set, trace projection and shared response."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random
from record_splits import e, pairs, safe, rank, subsets, conflicts

rng = Random(151)


def guard(v, f, w, eps):
    cost = lambda a: sum(w[x] for x in a)
    covers = [a for a in subsets(v) if all(c & a for c in f)]
    h = j = min(covers, key=cost)
    tau = cost(h)
    rng.shuffle(covers)
    for y in covers:
        assert all(c & ((y & h) | j) for c in f)
        if cost(y-h) > (1+eps)*(cost(y)-tau):
            assert cost(j-y)*(1+eps) > eps*cost(y-h)
            h = h | y
            j = j & y
    assert cost(h) <= (2+1/eps)*tau
    assert all(cost(y-h) <= (1+eps)*(cost(y)-tau) for y in covers)
    return tau, h


def weighted():
    v = set(range(8))
    for _ in range(80):
        w = [rng.randrange(9) for i in v]
        f = {c for c in subsets(v) if 1 <= len(c) <= 2 and rng.random() < .16}
        guard(v, f, w, Fraction(rng.randint(1, 4), 5))
    print("weighted systems", 80)


def traces():
    # Disjoint triples plus marked and bare crossing contacts.
    v = set(range(9))
    g = set().union(*(set(pairs({i, i+3, i+6})) for i in range(3)))
    g |= {e(0, 4), e(1, 5), e(2, 6)}
    bad = conflicts(v, g)
    selections = [a for a in subsets(v) if safe(a, bad)]
    eps = Fraction(1, 3)
    count = 0
    for _ in range(12):
        w = [rng.randint(1, 9) for x in v]
        cost = lambda a: sum(w[x] for x in a)
        f = max(map(cost, selections))
        for i in ({0, 1, 2}, {3, 4, 5}):
            t = max((a for a in selections if not a & i), key=cost)
            loss = cost(v-i-t)
            for x in subsets(i):
                pr = {a-x for a in bad if a <= x | t}
                assert all(1 <= len(a) <= 2 for a in pr)
                tau, h = guard(t, pr, w, eps)
                assert tau >= cost(t)+cost(x)-f
                for s in selections:
                    if s & i != x:
                        continue
                    y = t-s
                    assert cost(y)-tau <= f-cost(s)+loss
                    assert cost(y-h) <= (1+eps)*(f-cost(s)+loss)
                    count += 1
    print("trace checks", count)


def family(m):
    a, b, d = (set(range(i*m, (i+1)*m)) for i in range(3))
    g = set().union(*(set(pairs({x, x+m, x+2*m})) for x in a))
    paths = [3*m+4*i for i in range(m+3)]
    g |= {e(x+j, x+j+1) for x in paths for j in range(3)}
    ends = {x+j for x in paths for j in (0, 3)}
    off = paths[-1]+4
    ext = set(range(off, off+3*m+2))
    for i, x in enumerate(sorted(ext)):
        col = (a, b, d)[i//(m+1)]
        g |= {e(x, y) for y in ends | col}
    v = a | b | d | ext | {x+j for x in paths for j in range(4)}
    bad = conflicts(v, g)
    assert len([c for c in bad if len(c) == 3]) == m
    c = 4*m+6
    r = ext | {x+1 for x in paths}
    assert len(r) == c-1 and safe(r, bad)
    assert all(not safe(r | {x}, bad) for x in v-r)
    assert safe(a | b | {x+j for x in paths for j in (0, 2)}, bad)
    # Exact rank by the occupied exterior groups. Their members are
    # twins. The remaining blocks have at most four vertices each.
    for mask in range(8):
        occ = [i for i in range(3) if mask & (1 << i)]
        allowed = v-ext
        for i in occ:
            allowed -= (a, b, d)[i] | ends
        val = sum((m+1, m+1, m)[i] for i in occ)
        for block in ([{x, x+m, x+2*m} for x in a] +
                      [set(range(x, x+4)) for x in paths]):
            val += rank(block & allowed, {q for q in bad if q <= block})
        assert (val < c if mask else val == c)
    after = conflicts(v, g-{e(0, m)})
    assert all(any(p <= q for p in after) for q in bad)
    assert sum(len(p) == 3 for p in after) == m-1
    for k in range(2, m//2+1):
        opened = sorted(d)[:2*k]
        left, right = set(opened[:k]), set(opened[k:])
        out = {edge for edge in g if not edge & set(opened)}
        out |= {e(x, y) for x in left for y in right | a}
        out |= {e(x, y) for x in right for y in b}
        new = conflicts(v, out)
        assert safe(r | left, new) and safe(r | right, new)
        assert len(r | left) > c
    print("shared exterior at cap", c, "tested prefixes", m//2-1)


def label_control():
    # Collapse each independent class to one copy for incidence checks.
    # The asymptotic forbidden-intersection estimate is an external input.
    r = 4
    n = 3*r-4
    sets = [set(s) for s in combinations(range(n), r)]
    m = len(sets)
    v = set(range(m+n))
    g = {e(i, j) for i, j in combinations(range(m), 2)
         if len(sets[i] & sets[j]) == 1}
    incidence = {e(i, m+x) for i, a in enumerate(sets) for x in a}
    bad = conflicts(v, g | incidence)
    assert all(len(c) == 3 for c in bad)
    assert len(bad) == len(g)
    for x in range(n):
        cover = {m+x} | {i for i, a in enumerate(sets) if x not in a}
        assert all(c & cover for c in bad)
        assert len(cover) == 1+m-comb(n-1, r-1)
    assert Fraction(comb(n-1, r-2), m) == Fraction(r*(r-1), n*(n-r+1))
    print("incidence classes and projected triangles", n, len(bad))


if __name__ == "__main__":
    weighted()
    traces()
    for size in (4, 7, 12):
        family(size)
    label_control()
