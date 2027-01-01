"""Finite checks of routed requests. No search for Ramsey numbers."""
from random import Random
from itertools import combinations
from record_splits import rank, safe, conflicts, subsets, e, pairs

rng = Random(151)


def verify(req, edges, rows):
    sites = set(req)
    assert conflicts(sites, edges) == edges
    real = {v: set().union(*(rows[x] for x in d)) for v, d in req.items()}
    for u, v in edges:
        assert not req[u] & req[v] and not real[u] & real[v]
    count = 0
    def visit(chosen, remaining):
        nonlocal count
        assert len(chosen) <= len(set().union(*(req[v] for v in chosen)))
        count += 1
        while remaining:
            v = remaining.pop()
            visit(chosen | {v}, {u for u in remaining if e(u, v) not in edges})
    visit(set(), set(sites))
    return count


def path_tests():
    wins = stalls = 0
    for _ in range(160):
        labels = set(range(7))
        k = {c for c in pairs(labels) if rng.random() < .22}
        rows = {x: {i for i in range(5) if rng.random() < .56} for x in labels}
        paths = []
        for x in labels:
            seen = {x: [x]}
            todo = [x]
            while todo:
                y = todo.pop()
                for z in labels-set(seen):
                    if e(y, z) in k:
                        todo.append(z)
                        seen[z] = seen[y]+[z]
            paths.extend(p for y, p in seen.items() if x != y and not rows[x] & rows[y])
        if paths:
            p = max(paths, key=len)
            req = {0: {p[0]}, 1: {p[-1]}}
            for x, y in zip(p, p[1:]):
                req[len(req)] = {x, y}
            for x in labels-set(p):
                req[len(req)] = {x}
            verify(req, {e(0, 1)}, rows)
            assert len(req) == len(labels)+1
            wins += 1
        else:
            # In the stalled case even the graph of all permissible site
            # adjacencies has no edge within any request component.
            allowed = [s for s in subsets(labels) if s and set(pairs(s)) <= k]
            for a, b in combinations(allowed, 2):
                if a & b or any(rows[x] & rows[y] for x in a for y in b):
                    continue
                reach = set(a)
                for _ in labels:
                    reach |= {x for x in labels-reach if any(e(x, y) in k for y in reach)}
                assert not reach & b
            stalls += 1
    assert wins and stalls
    print("paths, stalled systems:", wins, stalls)


def route(h, q, edges, lengths):
    # Starts 0,...,h-1 form a maximum independent set of q.
    req = {v: {i for i in range(h) if e(v, i) in edges} for v in q if v >= h}
    rows = {i: {i} for i in range(h)}
    paths = []
    for i, length in enumerate(lengths):
        p = [i]
        for _ in range(length):
            y = len(rows)
            rows[y] = {-1}  # every nonstart uses the same bundle
            req[max(q)+y] = {p[-1], y}
            p.append(y)
        if length:
            req[i] = {p[-1]}
        paths.append(p)
    adj = {c for c in edges if c <= set(req)}
    assert len(req)-len(rows) == len(q)-2*h+sum(map(bool, lengths))
    return req, adj, rows, paths


def routes():
    q = set(range(5))
    cycle = [0, 2, 1, 3, 4]
    edges = {e(x, cycle[i-1]) for i, x in enumerate(cycle)}
    checks = 0
    for lengths in ([0, 0], [0, 4], [3, 2], [1, 5]):
        req, adj, rows, _ = route(2, q, edges, lengths)
        checks += verify(req, adj, rows)
    print("independent selections on partial and full routes:", checks)


def physical():
    # One concrete template for the family. No assertion of optimality here.
    even = {i for i in range(32) if i.bit_count() % 2 == 0}
    f = {c for c in pairs(even) if (min(c)^max(c)).bit_count() == 4}
    l = {0, 3, 5, 9, 17}
    h = len(l)
    assert safe(l, f) and rank(even, f) == h
    names = sorted(l)+sorted(even-l)
    q = set(range(len(names)))
    graph = {frozenset(names.index(x) for x in c) for c in f}
    req, adj, _, paths = route(h, q, graph, [1]*h)
    t = 2*h
    a = set(range(t))
    b = set(range(30, 30+t))
    # y_i -> u_i paths. B is ordered x_i then v_i.
    g = {e(i, j) for i in a for j in b if i < h or j < 30+h}
    d = len(q)-h-h//2
    common = set(range(60, 60+d))
    p, r = set(range(80, 90)), set(range(90, 100))
    priv = {x: x+100 for x in a | b}
    rows = {i: {priv[i]} | (p if i >= h else set()) for i in a}
    checks = verify(req, adj, rows)
    for i in a | b:
        for y in (rows[i] | common if i in a else {priv[i]} | r):
            g.add(e(i, y))
    pool = set(priv.values()) | common | p | r
    leaves = {x+200 for x in pool}
    old = a | b | pool | leaves
    g.update(e(x, x+200) for x in pool)
    top = leaves | set(range(h, t)) | set(range(30+h, 30+t))
    assert len(old) == 2*len(top) and safe(top, g) and conflicts(old, g) == g
    site = {v+500 for v in req}
    labels = {i+600 for i in a}
    new = site | labels | (pool-common) | leaves
    fo = {c for c in g if c <= new}
    fo.update(frozenset(x+500 for x in c) for c in adj)
    for v, ask in req.items():
        fo.update(e(v+500, i+600) for i in ask)
        fo.update(e(v+500, y) for i in ask for y in rows[i])
    fo.update(e(i, y) for i in labels for y in r | {priv[j] for j in b})
    assert conflicts(new, fo) == fo
    # Site independence is exactly t by verify and the t independent labels.
    # Exterior has one matching edge per surviving contact plus orphan leaves.
    assert safe(labels | leaves, fo) and len(labels | leaves) == len(top)
    assert len(new)-len(old) == h//2
    print("routed selections, physical gain:", checks, len(new)-len(old))


if __name__ == "__main__":
    path_tests()
    routes()
    physical()
