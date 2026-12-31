"""Regression checks for FullStarts.md. Requires networkx."""
from itertools import combinations, product
from math import comb, exp
import networkx as nx
from cut_rewiring import powers, edge, conflicts, safe


def flow(menus, D, q):
    net = nx.DiGraph()
    cap = len(menus)*D+1
    for i, pairs in enumerate(menus):
        net.add_edge("s", ("i", i), capacity=D)
        for x, y in pairs:
            assert x != y
            net.add_edge(("i", i), ("x", x), capacity=1)
            net.add_edge(("x", x), ("p", i, y), capacity=cap)
            net.add_edge(("p", i, y), ("t", y), capacity=1)
            net.add_edge(("t", y), "end", capacity=q)
    f, data = nx.maximum_flow(net, "s", "end")
    routes = [(i, x, y) for i, pairs in enumerate(menus) for x, y in pairs
              if data["x", x]["p", i, y]]
    assert len(routes) == f == len({x for _, x, _ in routes})
    assert len({(i, y) for i, _, y in routes}) == f
    _, (left, right) = nx.minimum_cut(net, "s", "end")
    Z = {z[1] for z in left if z[0] == "t"}
    B = set()
    for i, pairs in enumerate(menus):
        if ("i", i) in right:
            continue
        X = {x for x, y in pairs if ("x", x) in right}
        Y = {y for x, y in pairs if ("p", i, y) in left and y not in Z}
        assert all(x in X or y in Y or y in Z for x, y in pairs)
        if len(X)+len(Y) < D:
            B.add(i)
    assert f >= D*(len(menus)-len(B))+q*len(Z)
    return routes, B, Z


def refund(u):
    m, a = 5*u, 2*u
    cycle = {edge(i, (i+1) % 5) for i in range(5)}
    assert u*max(map(len, safe(set(range(5)), cycle))) == a
    for x, y in product(range(2), repeat=2):
        assert max(i+j for i, j in product(range(2), repeat=2)
                   if not (x*i or i*j or j*y)) == 1-x*y
    L = comb(m*m, 2)
    for weight, paid in ((1, 0), (2, a)):
        upper = max(L+weight*a+(m-paid if not z else z-comb(z, 2))
                    for z in range(m*m+1))
        assert upper == L+a+m
    menus = [{((i, j), j) for j in range(m)} for i in range(m)]
    routes, B, Z = flow(menus, 3, 2)
    assert len(routes) < 3*m and m <= 2*(m-3-a)
    assert B and len(Z) >= m-3 and len(Z) < len(B)+m-3-a
    assert m-a == 3*u


def local():
    v = set(range(10))
    edges = {edge(0, i) for i in range(1, 7)}
    edges |= {edge(i, i+3) for i in range(1, 4)}
    edges |= {edge(i, i+6) for i in range(1, 4)}
    bad = conflicts(v, edges)
    choices = safe(v, edges)
    c = max(map(len, choices))
    for s in choices:
        if 0 not in s:
            continue
        for points in product(*[{i, i+3}-s for i in range(1, 4)]):
            r = set(points)
            ordinary = s-{0}
            cross = [z for z in bad if z <= r | ordinary and z & r and z & ordinary]
            for proj in product(*[list(product(z & r, z & ordinary)) for z in cross]):
                graph = nx.Graph()
                graph.add_edges_from(proj)
                assert len(nx.max_weight_matching(graph, maxcardinality=True)) >= 3-1-(c-len(s))


def separation():
    # Two roles on the same physical vertices, opposite orientations.
    menus = [{(x, x+4) for x in range(4)}, {(x+4, x) for x in range(4)}]
    routes, _, _ = flow(menus, 4, 1)
    assert len(routes) == 8
    possible = False
    for red in powers(range(8)):
        kept = [(i, x, y) for i, x, y in routes if x in red and y not in red]
        if all(sum(i == j for i, x, y in kept) >= 2 for j in range(2)):
            assert len(set().union(*({x, y} for _, x, y in kept))) == 2*len(kept)
            possible = True
    assert possible
    # Both unit bottlenecks matter.
    assert len(flow([{(0, 1), (0, 2)}], 2, 2)[0]) == 1
    assert len(flow([{(0, 2), (1, 2)}], 2, 2)[0]) == 1
    q, h, m, n = 10**12, 3, 10**16, 10**32
    p = q**(-1/6)
    D = int((1+6*p)*q*h)+1
    assert m*exp(-p**4*D/4)+n*exp(-p**3*q/3) < 1
    assert (1-2*p)*D >= (1+p)*q*h


if __name__ == "__main__":
    local()
    separation()
    for u in (6, 7, 11):
        refund(u)
    print("Local projections, both cut charges, role separation and linear refunds passed.")
