"""Finite checks for CrossingWitnesses, using the standard library."""
from collections import Counter
from itertools import permutations
from random import Random
from record_splits import pairs, safe, rank, subsets, conflicts


def crossing():
    v = set(range(9))
    x = {0, 1, 2}
    w = v-x
    triangles = [x, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {0, 4, 5}]
    g = {p for t in triangles for p in pairs(t)}
    bad = conflicts(v, g)
    assert all(len(f) == 3 for f in bad)
    assert rank(v, bad) == len(w) == 6 and safe(w, bad)
    law = [v-z for z in ({2, 3, 5}, {1, 4, 7}, {0, 6, 8})]
    assert all(safe(r, bad) for r in law)
    assert all(sum(i in r for r in law) == 2 for i in v)
    # This is an optimal law by its average marginal 6/9.
    count = shared = 0
    for order in permutations(f for f in bad if f & x and f & w):
        for h in (2, 3, 4):
            load = Counter()
            chosen = []
            for f in order:
                if all(load[i] < (h if i in w else 1) for i in f):
                    chosen.append(f)
                    load.update(f)
            used = {i for i in x if load[i]}
            sat = {i for i in w if load[i] == h}
            rem = x-used
            assert not any(f <= rem | (w-sat) for f in order)
            assert all(safe((r & rem) | (w-sat), bad) for r in law)
            assert h*len(x) <= (2*h+2)*len(chosen)
            shared += max(load[i] for i in w) >= 2
            for cover in subsets(v):
                if not cover & x:
                    continue
                hits = sum(bool(f & cover) for f in chosen)
                assert hits <= len(cover & x)+h*len(cover & w)
                if hits == len(chosen):
                    assert len(cover) >= 1+(len(chosen)-1+h-1)//h
                count += 1
    assert shared
    print("cover comparisons, crossing orders with reuse", count, shared)


def elimination():
    rng = Random(151)
    checked = 0
    # Sample parameters near the boundary, including zero slack in g.
    for _ in range(5000):
        c = rng.randrange(20, 10**6)
        r = c-rng.randrange(c//15+1)
        b = max((2*r+2)//3, (15*c+32*r-44+62)//63, (7*c+13*r-19+26)//27)
        p = r-rng.randrange(c//100+1)
        a = c+2*p-4*b
        if a < 3:
            continue
        for d in (1, a//3, rng.randint(1, a//3)):
            m = p-b-d
            gap = c-p-b+3*m
            assert gap == a-3*d >= 0
            s = 4*gap+20*(d-1)+1
            assert 1 <= s <= m
            j = s+4*(d-1)+1
            assert 6*s > 5*(j-1)+4*gap
            assert 3*m+2*j <= p
            checked += 1
    assert checked
    print("integer substitutions", checked)


if __name__ == "__main__":
    crossing()
    elimination()
