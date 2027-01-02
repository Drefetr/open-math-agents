"""Small regression checks for PairPrices. No asymptotic constants assumed."""
from itertools import combinations
from random import Random

import numpy as np
from scipy.optimize import linprog

from shared_diamond_payments import forbidden, safe, sets


def law():
    v = set(range(9))
    edges = [(i, j) for i, j in combinations(v, 2) if i//3 == j//3]
    fs = forbidden(v, edges)
    # Every triangle-free four-set is bipartite. Every such set here has an edge.
    choices = [set(j) for j in combinations(v, 4) if safe(set(j), fs)]
    x = np.array([[i in j for j in choices] for i in sorted(v)], dtype=float)
    z = np.array([x[i]*x[j] for i, j in edges])
    assert min(z.sum(axis=0)) >= 1
    rng = Random(151)
    for p in (np.full(9, 4/9), np.array([6, 5, 5]*3)/12):
        cap = np.array([1.05*p[i]*p[j] for i, j in edges])
        sol = linprog(np.zeros(len(choices)), A_eq=x, b_eq=p, A_ub=z, b_ub=cap)
        assert sol.success and abs(sum(sol.x)-1) < 1e-8
        assert np.allclose(x @ sol.x, p) and np.all(z @ sol.x <= cap+1e-8)
        for _ in range(40):
            s = np.array([rng.uniform(-1, 1) for i in v])
            s -= (s @ p)/4
            w = np.array([rng.random() for e in edges])
            assert max(s @ x - w @ z) >= -w @ cap-1e-8


def returns():
    v = set(range(8))
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
             (2, 4), (2, 5), (4, 5), (5, 6), (6, 7)]
    fs = forbidden(v, edges)
    seen = set()
    for u in sets(v):
        inside = forbidden(u, edges)
        for fixed in (False, True):
            region = v-u if fixed else v
            lists = {i: set() for i in u}
            for i in u:
                for f in fs:
                    if i not in f or not f-{i} <= region:
                        continue
                    pair = f-{i}
                    if len(pair) == 1 or any(pair < t <= region-{i} for t in fs):
                        lists[i].add(min(pair))
            for j in sets(u):
                if not j or not safe(j, inside):
                    continue
                rem = region-j-set().union(*(lists[i] for i in j))
                extra = {x for x in rem if any(len(t) == 3 and x in t
                         and t-{x} <= j for t in fs)}
                rem -= extra
                intrinsic = forbidden(rem, edges)
                for t in sets(rem):
                    if safe(t, intrinsic):
                        assert safe(t | j, fs)
                seen.add((fixed, bool(extra), bool(intrinsic-fs)))
    assert all(any(a == mode and b for a, b, c in seen)
               and any(a == mode and c for a, b, c in seen) for mode in (0, 1))


def prices():
    # Check the coarse inequalities for reuse at most two, B=r.
    for r in (64, 100, 1000):
        m, h = r*r, 8
        b = r/(3*m)
        assert 15/8*m*h*b*b < r < h*(7*r/8-6*r*b-2*m*b)
        assert 4*b < 1


if __name__ == "__main__":
    law()
    returns()
    prices()
    print("PairPrices checks passed")
