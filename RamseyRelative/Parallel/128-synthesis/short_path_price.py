"""Local checks for the joint price, without searching over orders."""
from collections import Counter
from itertools import combinations
from math import sqrt, ceil, log
from shared_relay_loss import edge, induced, forbidden, safe, subsets


def cells():
    # Five disjoint links. Two new edges to adjacent points in
    # DIFFERENT links must now be treated as a collision.
    A = set(range(5))
    g = {}
    for i in A:
        edge(g, i, i+5)
    edge(g, 6, 7)
    for v in (5, 8, 9):
        edge(g, v, 10)
    H = induced(g, A)
    eligible = [(x, y) for x, y in combinations(range(5, 10), 2)
                if y not in H[x] and not H[x] & H[y]]
    checked = 0
    for E in subsets(eligible):
        J = induced(H, set())
        for x, y in E:
            edge(J, x, y)
        collision = any(H[x] & (J[z]-H[z]) for z in J for x in J[z]-H[z])
        triangle = any((J[x]-H[x]) & (J[y]-H[y]) for x, y in E)
        assert (collision or triangle) == any(J[x] & J[y] for x, y in E)
        if collision or triangle:
            continue
        checked += 1
        F = forbidden(J)
        for T in subsets(J):
            if not safe(F, T):
                continue
            free = {i for i in A if i+5 not in T}
            assert safe(forbidden(g), T | free)
    assert checked > 1 and (5, 6) in eligible and (5, 7) in eligible
    assert H[5] & H[8] == {10}


def packing(t, b):
    # Dense cross contacts on one part, many simultaneous outer
    # witnesses on the other. Every point has its own centre.
    g = {}
    A = set(range(24))
    for i in A:
        edge(g, i, i+24)
    for x in range(24, 30):
        for y in range(30, 36):
            edge(g, x, y)
    for z in range(48, 56):
        for x in range(36, 48):
            edge(g, x, z)
    for i in A:
        edge(g, i, 56)
    forbidden(g)
    shared = {x for x in g if len(g[x] & A) > 1}
    assert shared == {56}
    U = set(g)-A-shared
    L = {x for x in U if g[x] & A}
    three, deg = [], Counter()
    for x, y in combinations(sorted(L), 2):
        if y in g[x] and max(deg[x], deg[y]) < t:
            three.append((x, y))
            deg.update([x, y])
    paid = {x for x in L if deg[x] == t}
    live = L-paid
    assert all(len(g[x] & live) < t for x in live)
    assert t*len(paid) <= 2*len(three)
    used, load = set(), Counter()
    while True:
        outer = {z for z in U-L if load[z] < b}
        T = {x for x in range(36, 48) if load[x] < b}
        assert safe(forbidden(g), T)
        if len(T) < 2 or not outer:
            break
        fresh = set(combinations(sorted(T), 2))-used
        assert len(fresh) >= len(T)*(len(T)-b)/2
        if not fresh:
            break
        x, y = min(fresh)
        z = min(g[x] & g[y] & outer)
        used.add((x, y))
        load.update([x, y, z])
    assert max(load.values()) == b
    assert b*sum(v == b for v in load.values()) <= 3*len(used)


def scale():
    # Evaluate the finite test at its asymptotic choices, no graph search.
    C = 10**32
    r = int(C/log(4*C))
    s = r//2
    t = int(sqrt(s)/8)
    h = ceil((C/t)**(1/3))
    D = max(1, sqrt(3*sqrt(r*C*t)+C*t/h), 3*sqrt(2*C*t/s)+2*C*t/(s*h)+h*t)
    assert s > 8192*D*log(4*C)
    m = s//2
    assert 256*(m+1)*D*log(4*C) < m*m/8
    assert m*t*t <= m*m/32


if __name__ == '__main__':
    cells()
    packing(2, 3)
    packing(4, 5)
    scale()
    print("Short path price: cross collisions, returns, capacities and scales passed.")
