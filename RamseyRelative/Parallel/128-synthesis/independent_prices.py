"""Finite checks for IndependentPrices, independent of asymptotic constants."""
from fractions import Fraction as F
from itertools import combinations

import numpy as np
from scipy.optimize import linprog

from shared_diamond_payments import forbidden, safe, sets


def moment():
    # Two adjacent points with one common blocker, plus private blockers.
    xi = F(1, 4)
    rho = xi**3
    a, b = {1, 2, 3}, {1, 4}
    for y in (b, b | {2}):
        single = joint = F(0)
        for omitted in sets(a | y):
            mass = xi**len(omitted)*(1-xi)**len((a | y)-omitted)
            if a <= omitted:
                single += mass*rho/xi**len(a)
                if y <= omitted:
                    joint += mass*rho**2/xi**(len(a)+len(y))
        assert single == rho
        assert joint == rho**2/xi**len(a & y)
        assert (joint <= rho**2/xi) == (len(a & y) <= 1)


def make_lists(v, e):
    fs = forbidden(v, e)
    lists = {i: {i} for i in v}
    for i in v:
        for f in fs:
            if i in f and (len(f) == 2 or any(f-{i} < g and g != f for g in fs)):
                lists[i].add(min(f-{i}))
    return lists


def restoration():
    v = set(range(8))
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
             (2, 4), (2, 5), (4, 5), (5, 6), (6, 7)]
    fs = forbidden(v, edges)
    frozen = make_lists(v, edges)
    changed = False
    for z in [set()] + [{i} for i in v]:
        w = v-z
        new = make_lists(w, edges)
        changed |= any(new[i] != frozen[i]-z for i in w)
        for a in [new, frozen]:
            for j in sets(w):
                if not j or any({x, y} <= j for x, y in edges):
                    continue
                rem = w-set().union(*(a[i] for i in j))
                for x, y in edges:
                    if {x, y} <= rem:
                        assert sum({x, y, i} in fs for i in j) <= 1
                intrinsic = forbidden(rem, edges)
                assert all(safe(t | j, fs) for t in sets(rem) if safe(t, intrinsic))
    assert changed


def optimization():
    # Triangles plus bare edges between successive triangles.
    v = set(range(12))
    edges = [(x, y) for x, y in combinations(v, 2) if x//3 == y//3]
    edges += [(i, (i+3) % 12) for i in v]
    r = 3
    choices = [set(c) for c in combinations(v, r)
               if all(not {x, y} <= set(c) for x, y in edges)]
    mat = np.array([[i in j for j in choices] for i in sorted(v)], dtype=float)
    for p in (np.full(12, .25), np.array([.2, .25, .3]*4)):
        sol = linprog(np.zeros(len(choices)), A_eq=mat, b_eq=p)
        assert sol.success and np.allclose(mat @ sol.x, p)
        assert abs(sol.x.sum()-1) < 1e-8
        q = np.array([len(make_lists(v, edges)[i])+i % 5 for i in sorted(v)])
        assert min(q @ mat) <= q @ p+1e-9


def rounding():
    # Test the price calculation only, using synthetic B, no Ramsey table.
    for t in (8, 16, 32):
        d, r = 3*t**3, t**2
        p = F(r, d)
        bill = 7*r*t*t+11
        total = (bill-1)//p
        q, extra = divmod(total, d)
        assert bill-1-p < p*(q*d+extra) <= bill-1
        assert p*total+d*p*p > bill


if __name__ == "__main__":
    moment()
    restoration()
    optimization()
    rounding()
    print("IndependentPrices checks passed")
