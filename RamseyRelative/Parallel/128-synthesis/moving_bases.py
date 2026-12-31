"""Exact finite checks for MovingBases.md. Requires networkx."""
from itertools import combinations
from fractions import Fraction
import networkx as nx
from cut_rewiring import conflicts, edge, powers, safe, rank


def check(v, e, pools, h=1, q=1, deleted=frozenset(), reverse=False):
    labels = set(pools)
    points = set.union(*pools.values())
    assert len(points) == sum(map(len, pools.values()))
    assert not labels & (deleted | points)
    assert all(edge(i, x) in e for i in labels for x in pools[i])
    bad = conflicts(v, e)
    c = rank(v, e)
    rem = v-deleted
    choices = safe(rem, {z for z in e if z <= rem})
    arcs = {}
    count = 0
    for s in choices:
        if any(s | {z} in choices for z in rem-s):
            continue
        a = s & labels
        if len(s)+h*len(a) <= c:
            continue
        r = {i: pools[i]-s for i in a}
        for b in powers(a)[1:]:
            pool = set().union(*(r[i] for i in b))
            # Every permitted thinning must allow the restoration in G.
            for lost in powers(pool):
                if any(len(lost & r[i]) > q*(h+1) for i in b):
                    continue
                assert any(not any(z <= t for z in bad)
                           for t in map(frozenset, combinations(pool-lost, (h+1)*len(b))))
                count += 1
        local = nx.DiGraph()
        local.add_nodes_from(["s", "t"])
        for i in a:
            local.add_edge("s", ("i", i), capacity=h+1)
            for x in r[i]:
                local.add_edge(("i", i), ("x", x), capacity=1)
        ordinary = s-a
        rest = set.union(*r.values())
        for z in bad:
            if z <= ordinary | rest and z & ordinary and z & rest:
                pick = max if reverse else min
                x, y = pick(z & rest), pick(z & ordinary)
                arcs[x, y] = (s, z)
                local.add_edge(("x", x), ("y", y), capacity=len(v)*(h+1)+1)
                local.add_edge(("y", y), "t", capacity=1)
        assert nx.maximum_flow_value(local, "s", "t") >= h*len(a)-(c-len(s))
    net = nx.DiGraph()
    net.add_nodes_from(["s", "t"])
    add = lambda u, v, c: net.add_edge(u, v, capacity=c)
    for i in labels:
        add("s", ("i", i), q*(h+1))
        for x in pools[i]:
            add(("i", i), ("x", x), 1)
    for x, y in arcs:
        add(("x", x), ("y", y), q*(h+1)*len(labels)+1)
        add(("y", y), "t", q)
    f, flow = nx.maximum_flow(net, "s", "t")
    value, (left, right) = nx.minimum_cut(net, "s", "t")
    assert f == value
    B = {i for i in labels if ("i", i) in left and
         sum(("x", x) in right for x in pools[i]) < q*(h+1)}
    Z = {y for x, y in arcs if ("y", y) in left}
    out = {(x, j) for x in rem-Z-(labels-B) for j in range(1+h*(x in B))}
    oe = {edge(u, w) for u, w in combinations(out, 2) if edge(u[0], w[0]) in e}
    assert len(out) >= len(rem)+h*len(labels)-f//q
    assert rank(out, oe) <= c
    routes = [(next(i for i in labels if x in pools[i]), x, y)
              for x, y in arcs if flow["x", x]["y", y]]
    assert len(routes) == f == len({x for i, x, y in routes})
    for i, x, y in routes:
        s, z = arcs[x, y]
        assert {i, y} <= s and x not in s and {x, y} <= z and z in bad
    return routes, len(out)-len(v), count


def roles(routes, q):
    # Exact fair-coin split and best integral matching in each outcome.
    verts = {x for _, x, _ in routes} | {y for _, _, y in routes}
    total = best = 0
    for z in powers(verts):
        graph = nx.Graph()
        bins = {}
        for i, x, y in routes:
            j = bins.get(i, 0)
            bins[i] = j+1
            if x in z and y not in z:
                graph.add_edge(("i", i, j//q), ("y", y))
                total += 1
        chosen = nx.max_weight_matching(graph, maxcardinality=True)
        best = max(best, len(chosen))
    assert Fraction(total, 2**len(verts)) == Fraction(len(routes), 4)
    return best


if __name__ == "__main__":
    # The two pools conflict completely. Only one owner can occur at a time.
    for q in (1, 2):
        a, b = set(range(2, 2+4*q)), set(range(2+4*q, 2+8*q))
        v = {0, 1} | a | b
        e = {edge(i, j) for i in a | {1} for j in b | {0}}
        assert rank(a | b, {z for z in e if z <= a | b}) < len(a | b)
        routes, gain, tested = check(v, e, {0: a, 1: b}, q=q)
        assert len(routes) == 4*q and tested and gain <= 0
        assert roles(routes, q) >= 2
    # A deficient cut really adds a vertex.
    r, gain, _ = check(set(range(6)), {edge(0, x) for x in range(1, 6)},
                       {0: set(range(1, 6))})
    assert not r and gain == 1
    # The pool consists of one side of each real triangle at the label.
    # Its other endpoints can witness mixed conflicts.
    v = set(range(13))
    e = {edge(0, i) for i in range(1, 9)}
    e |= {edge(i, i+4) for i in range(1, 5)}
    e |= {edge(i, i+8) for i in range(1, 5)}
    for reverse in (False, True):
        r, _, count = check(v, e, {0: set(range(1, 5))}, reverse=reverse)
        assert count and r
    print("Moving restorations, physical roles, marked contacts and profitable cut passed.")
