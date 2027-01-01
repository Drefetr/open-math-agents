"""Small exact graph checks and independent numerical marginal LP checks."""
from itertools import combinations
from random import Random

from scipy.optimize import linprog
from record_splits import conflicts, e, rank, safe


def subsets_of(v, size):
    for s in combinations(sorted(v), size):
        yield frozenset(s)


def threshold(c, r):
    return min(r, max((2*r+2)//3, (c+2*r+1)//4))


def marginal(v, sets):
    # Dual LP maximizes minimum trace weight.
    n = len(v)
    rows = [[-int(x in s) for x in v]+[1] for s in sets]
    sol = linprog([0]*n+[-1], A_ub=rows, b_ub=[0]*len(rows),
                  A_eq=[[1]*n+[0]], b_eq=[1])
    assert sol.success
    return -sol.fun, dict(zip(v, sol.x))


def check(v, g, r, b):
    bad = conflicts(v, g)
    c = rank(v, bad)
    choices = [s for s in subsets_of(v, r) if safe(s, bad)]
    t, dual = marginal(v, choices)
    surviving = {}
    for y in subsets_of(v, b):
        after = conflicts(v-y, g)
        surviving[y] = [s for s in choices if not s & y and safe(s, after)]
        assert surviving[y]
    b0 = threshold(c, r)
    if b >= b0:
        assert t <= r/(2*r+b-b0)+1e-9
    if t > .5+1e-9:
        p = set(sorted(v, key=dual.get, reverse=True)[:r+b])
        assert all(len(p & s) > b for s in choices)
        for y in subsets_of(p, b):
            after = conflicts(v-y, g)
            assert rank(p-y, {f for f in after if f <= p-y}) > b

    rng = Random(151)
    count = 0
    for _ in range(8):
        weights = {x: rng.randint(1, 12) for x in v}
        wt = lambda s: sum(weights[x] for x in s)
        p = set(sorted(v, key=weights.get, reverse=True)[:r+b])
        for y in subsets_of(p, b):
            assert all(wt(s) <= wt(p-y) for s in surviving[y])
        if b < b0 or b >= r:
            continue
        pool, block = p.copy(), set()
        for f in sorted(bad, key=lambda f: tuple(sorted(f))):
            if f <= pool:
                pool -= f
                block.update(f)
                if len(block)-rank(block, {a for a in bad if a <= block}) >= r-b:
                    break
        assert len(block) <= r
        l = block | set(sorted(p-block)[:r-len(block)])
        for first in surviving[frozenset(p-l)]:
            hit = first & p
            assert len(hit) <= b
            a = hit | set(sorted(p-hit)[:b-len(hit)])
            for second in surviving[frozenset(a)]:
                assert wt(first)+wt(second) <= wt(v)
                count += 1
    print("order, cap, size, price, marginal, comparisons", len(v), c, r, b, t, count)
    return count


def controls():
    v = set(range(10))
    g = {e(i+j, i+(j+1) % 5) for i in (0, 5) for j in range(5)}
    assert check(v, g, 3, 2)
    check(v, g, 3, 3)
    # Two triangles, disjoint from a pentagon. Include both kinds of clique.
    v = set(range(11))
    g = {e(j, (j+1) % 5) for j in range(5)}
    g |= {e(i+j, i+(j+1) % 3) for i in (5, 8) for j in range(3)}
    assert check(v, g, 4, 3)
    # A positive half obstruction. An outside tip keeps a remaining
    # complete bipartite trace supported after one deletion.
    v = set(range(6))
    g = {e(i, j) for i, j in combinations(v, 2) if i//2 != j//2}
    check(v, g, 4, 1)
    l = {0, 1, 2, 3}
    after = conflicts(v-{4}, g)
    assert rank(l, {f for f in after if f <= l}) == 4
    assert rank(l, conflicts(l, g)) == 2


if __name__ == "__main__":
    controls()
