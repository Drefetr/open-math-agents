"""Small independent LP and actual-response checks for ScheduledTriangles."""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from shared_diamond_payments import forbidden, safe, sets
from reversible_pairs import grouping


def pack(v, triangles, w):
    ts = [t for t in triangles if t <= v]
    if not ts:
        return {}, {x: 0 for x in v}
    points = sorted(v)
    a = np.array([[int(x in t) for t in ts] for x in points])
    loads = np.array([float(w[x]) for x in points])
    primal = linprog(-np.ones(len(ts)), A_ub=a, b_ub=loads)
    dual = linprog(loads, A_ub=-a.T, b_ub=-np.ones(len(ts)), bounds=(0, 1))
    assert primal.success and dual.success and abs(primal.fun+dual.fun) < 1e-8
    exact = lambda x: F(float(x)).limit_denominator(100000)
    prices = dict(zip(points, map(exact, dual.x)))
    mass = dict(zip(ts, map(exact, primal.x)))
    assert all(sum(m for t, m in mass.items() if x in t) <= w[x] for x in v)
    assert all(sum(prices[x] for x in t) >= 1 for t in ts)
    assert sum(mass.values()) == sum(w[x]*prices[x] for x in v)
    return mass, prices


def test(n, edges, r, raw, deletion_depth):
    v = set(range(n))
    w = {x: F(raw[x], sum(raw)) for x in v}
    weight = lambda s: sum(w[x] for x in s)
    h = forbidden(v, edges)
    triangles = [t for t in h if len(t) == 3]
    all_r = [s for s in sets(v) if len(s) == r and safe(s, h)]
    t = min(map(weight, all_r))
    assert t > F(1, 2)
    law, _ = pack(v, triangles, w)
    assert sum(law.values()) >= 2*t-1
    count = 0
    for d in sets(v):
        if len(d) > deletion_depth:
            continue
        graph = forbidden(v-d, edges)
        candidates = [s for s in all_r if not s & d and safe(s, graph)]
        adj = {x: {y for y in v-d if frozenset((x, y)) in edges} for x in v-d}

        def response(row):
            isolates = {x for x in row if not row & adj[x]}
            return next(s for s in candidates if not s & isolates
                        and all(not adj[x] & s & row for x in s & row))

        if not d:
            for q in all_r:
                first = response(q)
                second = response(first & q)
                assert not first & second & q
                active = sum(value for tri, value in law.items()
                             if len({tri & frozenset(s) for s in (q, first, second)
                                     if len(tri & s) == 2}) == 3)
                assert active >= sum(law.values())-(2-3*t)
        for i in sets(v-d):
            if any(adj[x] & i for x in i):
                continue
            neighbors = set().union(*(adj[x] for x in i))
            region = v-d-i-neighbors
            masses, cover = pack(region, triangles, w)
            assert sum(masses.values()) >= 2*t-1+weight(d)+weight(i)-weight(neighbors)
            # Exercise both an optimal cover and a nonintegral request.
            for x in (cover, dict.fromkeys(region, F(1, 3))):
                missed = dict.fromkeys(region, 0)
                for j in range(12):
                    lag = {a for a in region if missed[a] < j*(1-x[a])}
                    assert safe(lag | i, graph)
                    first = response(lag | i)
                    second = response(i | (first & lag))
                    assert not (first | second) & i
                    for a in region:
                        missed[a] += int(a not in first)+int(a not in second)
                        assert missed[a] >= (j+1)*(1-x[a])-1
            count += 1
    print('weight threshold, packing mass, conditional schedules:', t,
          sum(law.values()), count*2)


def budgets():
    for copies in (35, 75):
        n = copies*3
        for b in (13, 16):
            r = 2*copies-b
            t = F(r, n)
            for a in (0, 1, 4):
                u = F(a, n)
                # Disjoint triangles, first a points in distinct triangles.
                columns = [(i, i+1, i+2) for i in range(3*a, n, 3)]
                assert F(len(columns), n) >= 2*t-1+u
                groups = grouping(columns, 1)
                used = set()
                for group in groups:
                    nxt = used.union(*group)
                    if len(nxt) > b-a:
                        break
                    used = nxt
                price = 2*u + 2*F(len(used), 3*n)
                bound = 2*u + 2*(b-a-7)*(2*t-1+u)/(4*(n-a))
                assert bound <= price <= 2-3*t
    print('Grouped debit and common deletion checks passed.')


if __name__ == '__main__':
    edges = lambda n, pred: {frozenset((x, y)) for x, y in combinations(range(n), 2)
                              if pred(x, y)}
    test(6, edges(6, lambda x, y: x//2 != y//2), 4, [1]*6, 0)
    test(6, edges(6, lambda x, y: x//3 == y//3), 4, [3, 4, 4, 3, 3, 4], 0)
    test(9, edges(9, lambda x, y: x//3 == y//3), 5, [1]*9, 1)
    budgets()
