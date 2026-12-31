"""Finite checks for LostTips.md. Run with assertions enabled."""
from itertools import combinations, product
import networkx as nx
from cut_rewiring import powers, edge, conflicts, rank, safe


def small(v, edges):
    rows = safe(v, edges)
    c = max(map(len, rows))
    tops = [s for s in rows if not any(s < t for t in rows)]
    old = conflicts(v, edges)
    projections = 0
    for y in v:
        rem = v-{y}
        e = {f for f in edges if f <= rem}
        new = {f for f in conflicts(rem, e)-old if len(f) == 2}
        w = {i for i in rem if edge(i, y) in edges}
        assert all(f <= w for f in new)
        for i in w:
            cost = lambda a: len(a)+int(i in a)
            def cover(t):
                return min(cost(z) for z in powers(t) if all(not f <= t or z & f for f in new))
            predicted = max(cost(t & rem)-cover(t & rem) for t in tops)
            out = rem | {-1}
            oe = e | {edge(-1, z) for z in rem if edge(i, z) in e}
            assert rank(out, oe) == predicted
        for s in safe(rem, e):
            u = set().union(*(f for f in new if f & s))-s
            if not u:
                continue
            for z in powers(s-w):
                live = [f for f in old if f <= (s-z) | u]
                pairs = [list(product(f & u, (f & s)-w-z)) for f in live]
                assert all(pairs)
                values = []
                for proj in product(*pairs):
                    g = nx.Graph()
                    g.add_edges_from(proj)
                    nu = len(nx.max_weight_matching(g, maxcardinality=True))
                    assert c-len(s)+len(z) >= len(u)-nu
                    values.append(nu)
                    projections += 1
                assert min(values) == min(len(b) for b in powers((s-z) | u)
                                          if all(b & f for f in live))
    return projections


def core():
    # Whole independent classes. Y and Z are the two red classes.
    colours = ["YZ", "Qj", "Pl"]
    v = set("YZQjPlabcdef")
    e = {edge(i, j) for p, q in combinations(colours, 2) for i, j in product(p, q)}
    # a is the blue receiver, d the green receiver.
    for tri in ("abc", "def"):
        e |= {edge(i, j) for i, j in combinations(tri, 2)}
    e |= {edge("a", i) for i in "YP"} | {edge("d", i) for i in "YQ"}
    assert all(len(f) == 3 for f in conflicts(v, e))
    tables = {}
    for y, z in product(range(2), repeat=2):
        rem = v - (set() if y else {"Y"}) - (set() if z else {"Z"})
        live = {f for f in e if f <= rem}
        bare = {f for f in conflicts(rem, live) if len(f) == 2}
        expected = set() if y else {edge("a", "P"), edge("d", "Q")}
        if not (y or z):
            expected |= {edge(i, j) for i, j in product("Qj", "Pl")}
        assert bare == expected
        rows = safe(rem, live)
        tables[y, z] = [[t for t in rows if t & {"a", "d"} == b]
                        for b in powers({"a", "d"})]
    for k, u in ((3, 1), (7, 3), (12, 2)):
        s0, c = k+u, 6*k+4
        best = 0
        for y, z in product(range(k+1), range(2*k+1)):
            weights = dict.fromkeys(v, 1)
            weights.update(Y=y, Z=z, Q=s0, P=s0, j=3*k-s0, l=3*k-s0)
            limits = [c-max(sum(weights[i] for i in t) for t in rows)
                      for rows in tables[int(y>0), int(z>0)]]
            assert min(limits) >= 0
            R = 3*k-y-z
            gain = min(limits[1]+limits[2], limits[3])-R
            assert max(limits[1:3]) <= R
            if y:
                assert gain <= 0
            elif z:
                assert min(limits) == 0
                assert limits[1:3] == [min(s0, R)]*2
                assert gain == 2*min(s0, R)-R
            else:
                assert gain == s0
            best = max(best, gain)
        assert best == s0


if __name__ == "__main__":
    v = set(range(7))
    e = {edge(0, i) for i in range(1, 5)} | {edge(i, i+1) for i in range(1, 4)}
    e |= {edge(1, 5), edge(4, 5), edge(5, 6), edge(4, 6)}
    count = small(v, e)
    assert count
    core()
    print("Weighted rank, exterior projections and two-receiver optima passed:", count)
