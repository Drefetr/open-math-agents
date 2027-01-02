"""Check the physical profile identity on mixed links of pentagon type."""
from collections import defaultdict, Counter
from itertools import product
from random import Random
from triangle_kernel import unit, join, triangles, links, has_five


def top(edges):
    # All components here map to C5, so C5 maps back iff there is a
    # closed walk of length five.
    graph = defaultdict(set)
    for x, y in edges:
        join(graph, x, y)
    todo = set(graph)
    keep = set()
    while todo:
        comp = {todo.pop()}
        stack = list(comp)
        while stack:
            new = graph[stack.pop()] & todo
            comp.update(new)
            todo -= new
            stack.extend(new)
        if has_five(graph, comp):
            keep.update(comp)
    return frozenset(e for e in edges if e <= keep)


def profiles(g):
    link = links(triangles(g))
    return {v: top({frozenset((a, b)) for a in link[v] for b in link[v][a]})
            for v in g}


def private(g, w):
    x, y = (20, w), (21, w)
    join(g, x, y)
    join(g, x, w)
    join(g, y, w)


def score(T):
    counts = Counter(s for s in T.values() if s)
    return len(counts), sorted(counts.values())


def check(l, r, rng, stats):
    g = defaultdict(set)
    h, *P = [unit(g, j, l) for j in range(r+1)]
    # Lower components distinguish twins in both hub and centre regions.
    private(g, (0, 0, 2, 0))
    private(g, P[0])
    extra = (10, 0)
    for i in range(5):
        x, y = (11, i), (11, (i+1) % 5)
        join(g, x, y)
        for v in (h, extra):
            join(g, v, x)
    T = profiles(g)
    assert len(T[extra]) == 5 and T[extra] < T[h]
    H = {x for x in g[h] if x[:3] == (0, 0, 0)} | {(11, 0)}
    U = {x for v in H for x in g[v] & g[h]}
    V = g[h]-U-H
    assert all(not g[x] & U for x in U)
    assert T[P[0]] == T[(1, 2, 0, 1)]
    assert T[(0, 0, 2, 0)] == T[(0, 0, 2, 1)]
    for k in range(12):
        W = set(g)-set(P)-{h}
        W -= set(rng.sample(sorted(W), k))
        q = defaultdict(set)
        for w in W:
            q[w] = g[w] & W
        C = {i: [(12, j, a) for a in range(2)] for j, i in enumerate(P)}
        for i, (a, b) in C.items():
            for u in (g[i] | U) & W:
                join(q, a, u)
            for u in (g[i] | V) & W:
                join(q, b, u)
            for j in P:
                if i != j:
                    join(q, a, C[j][1])
        actual = profiles(q)
        old_to_new = {}
        for w in W | set(P):
            new = set()
            for e in T[w]:
                if e <= W | set(P):
                    x, y = e
                    new.update(frozenset(pair) for pair in
                               product(C.get(x, [x]), C.get(y, [y])))
                if w in V and h in e and (e-{h}) <= V & W:
                    new.update(frozenset((e-{h}) | {b}) for a, b in C.values())
            predicted = top(new)
            assert old_to_new.setdefault(T[w], predicted) == predicted
            for x in C.get(w, [w]):
                assert actual[x] == predicted
                stats["profiles"] += 1
        assert score(actual) < score(T)
        stats["splits"] += 1


if __name__ == "__main__":
    stats = Counter()
    rng = Random(151)
    for params in [(2, 1), (2, 3), (3, 2)]:
        check(*params, rng, stats)
    print(dict(stats))
