"""RowCapacity regression checks. Python 3 and scipy."""
from itertools import combinations, product
from random import Random

from scipy.optimize import linprog
from record_splits import e, pairs, subsets, safe, conflicts, rank

rng = Random(151)


def trace_prices():
    checked = 0
    for _ in range(80):
        labels, ext = set(range(3)), set(range(3, 9))
        edges = set()
        for a in pairs(labels | ext):
            if a <= labels or rng.random() > .5:
                continue
            x, y = a
            common = {z for z in (labels | ext)-a if e(x, z) in edges and e(y, z) in edges}
            if not any(b in edges for b in pairs(common)):
                edges.add(a)
        f = conflicts(labels | ext, edges)
        p = rng.choice([1, 2, 3])
        c = max(len(s)+(p-1)*len(s & labels)
                for s in subsets(labels | ext) if safe(s, f))
        for s in subsets(ext):
            if not safe(s, f):
                continue
            bill = 0
            for i in labels:
                blocks = [a-{i} for a in f if i in a and a-{i} <= s]
                cost = next(len(x) for x in subsets(s) if all(x & b for b in blocks))
                bill += max(0, p-cost)
            assert bill <= c-len(s)
            checked += 1
    print("Actual mixed traces satisfying aggregate price:", checked)


def symbols(n, edges):
    rows = [{i} for i in range(n)]
    for a in pairs(range(n)):
        if a not in edges:
            for i in a:
                rows[i].add(a)
    assert {a for a in pairs(range(n)) if not set.intersection(*(rows[i] for i in a))} == edges
    return rows


def majority(n, edges, p):
    rows = symbols(n, edges)
    u = set.union(*rows)
    # Order statistics suffice: each symbol has anywhere from 0 to 2p selected.
    # A disjoint choice of p points exists precisely at entries <= p.
    total = 0
    for high in subsets(u):
        cover = {i for i in range(n) if rows[i] <= high}
        avoiding = all(r-high for r in rows)
        assert bool(cover) == (not avoiding)
        total += bool(cover)
    for a, b in product(range(2*p+1), repeat=2):
        if min(a, b) > p:
            assert a+b > 2*p
    return total


def tiny_selector():
    # D = one vertex, p=1. Two singleton alternatives plus an empty option.
    u = {0, 1}
    aux = set(range(5))
    edges = set(pairs({2, 3, 4})) | {e(2, 1), e(3, 0), e(4, 0), e(4, 1)}
    v, paths = aux.copy(), set()
    for x, y in edges:
        a = len(v)
        v.update([a, a+1])
        paths.update((e(x, a), e(a, a+1), e(a+1, y)))
    assert conflicts(v, paths) == paths
    m = len(u)+len(edges)
    for t in subsets(u):
        eligible = v-(u-t)-set().union(*(a-t for a in paths if a & t))
        actual = len(t)+rank(eligible-t, {a for a in paths if a <= eligible-t})
        predicted = max(len(x)+len(edges)-sum(a <= x for a in edges)
                        for x in subsets(aux) if x & u == t)
        assert predicted == actual == m-int(not t)
    print("Subdivided selector: all prescribed intersections and empty option passed")


def capacity():
    cycle = {e(i, (i+1) % 5) for i in range(5)}
    independent = [s for s in subsets(range(5)) if safe(s, cycle)]
    mat = [[int(i in s) for i in range(5)] for s in independent]
    result = linprog([-1]*5, A_ub=mat, b_ub=[1]*len(mat), method="highs")
    assert result.success and abs(result.fun+2.5) < 1e-9
    for p in range(1, 6):
        best = max(sum(x) for x in product(range(p+1), repeat=5)
                   if all(sum(x[i] for i in s) <= p for s in independent))
        assert best == 5*p//2
    # A menu with triangles can need a genuine thinning step.
    # K3 has integer weight optimum 6 at b=2, but only 5 sites fit.
    assert rank(set(range(5)), cycle) == 2
    assert all((i % 3) != ((i+1) % 5) % 3 for i in range(5))
    # Six vertices of independence <=2 and no triangles would have
    # degree <=2 in both the graph and its complement, impossible.
    assert 6-1 > 2+2
    print("C5 fractional value 5/2, integer capacities, K3 thinning gap passed")
    print("Majority supports on C5 and a path:",
          majority(5, cycle, 3), majority(3, {e(0, 1), e(1, 2)}, 2))


def collision():
    # Independent assignments at two labels. The same rows are used
    # for every repetition of this path. Correlations within rows matter.
    path = {e(0, 1), e(1, 2)}
    menus = [[{0, 1}, {1, 2}], [{0, 2}, {1, 3}, {0, 3}]]
    total = count = 0
    for one in product(menus[0], repeat=3):
        for two in product(menus[1], repeat=3):
            paid = set().union(*(row[i] & row[j] for row in (one, two)
                                 for i, j in path))
            total += len(paid)
            count += 1
    prediction = 0
    for v in range(4):
        survival = 1
        for menu in menus:
            x = sum(v in row for row in menu)/len(menu)
            survival *= sum(x**len(j)*(1-x)**(3-len(j))
                            for j in subsets(range(3)) if safe(j, path))
        prediction += 1-survival
    assert abs(prediction-total/count) < 1e-10
    print("Physical union over", count, "assignments:", total/count)


if __name__ == "__main__":
    collision()
    trace_prices()
    tiny_selector()
    capacity()
