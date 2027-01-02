"""Check the common deficit identity and the limits of individual tests."""
from itertools import combinations, product
from random import Random
from square_composition import graph, independent, subsets


def selections(g):
    return [s for s in subsets(g) if independent(g, s)]


def check(g, edges):
    sets = selections(g)
    b = max(map(len, sets))
    tops = [s for s in sets if len(s) == b]
    ends = set().union(*edges)
    assert all(len(g[i] & ends) == 1 for i in ends)
    available = []
    for x, y in edges:
        options = [s for s in sets if not s & (ends - {x, y})]
        available.append(options)
        for i in options:
            hit = all(i & t for t in tops if t & {x, y})
            assert hit == all(len(t) + sum(not r & t for r in (g[x], g[y], i))
                              <= b + 1 for t in sets)
    count = 0
    for guards in product(*available):
        data = list(zip(edges, guards))
        compact = max(len(t) + sum(bool(t & {x, y}) and not t & i
                                   for (x, y), i in data) for t in sets)
        direct = max(len(t) + sum(max(0, sum(not t & r for r in (g[x], g[y], i)) - 1)
                                  for (x, y), i in data) for t in sets)
        assert compact == direct
        count += 1
    for x, z in combinations(g, 2):
        if x in g[z] or g[x] & g[z]:
            continue
        rows = (g[x] | {z}, g[z] | {x}, {x, z})
        assert all(independent(g, r) for r in rows)
        for t in sets:
            need = sum(not t & r for r in rows) - 1
            assert any(len(s) >= need and not t & s and independent(g, s | t)
                       for s in subsets({x, z}))
    return count


def controls():
    path = graph(5, [(i, i+1) for i in range(4)])
    edges = [(0, 1), (3, 4)]
    check(path, edges)
    for t in selections(path):
        for x, y in edges:
            assert len(t) + sum(not t & r for r in (path[x], path[y], {2})) <= 4
    t = {0, 4}
    assert len(t) + sum(sum(not t & r for r in (path[x], path[y], {2})) - 1
                        for x, y in edges) > 3
    g = graph(7, [(0, 1), (0, 4), (1, 2), (2, 3), (2, 5), (3, 6), (4, 5), (5, 6)])
    check(g, [(2, 5)])
    sets = selections(g)
    assert max(map(len, sets)) == 3
    tops = [t for t in sets if len(t) == 3]
    assert set.union(*tops) == set(g)
    assert all(any(not t & s for t in tops) for s in sets)
    assert [t for t in tops if not t & {1, 3, 4}] == [{0, 2, 6}]


if __name__ == "__main__":
    controls()
    random = Random(151)
    total = 0
    for _ in range(32):
        edges = [(0, 1), (2, 3)]
        g = graph(8, edges)
        for u, v in combinations(g, 2):
            if v >= 4 and not g[u] & g[v] and random.random() < 0.42:
                g[u].add(v)
                g[v].add(u)
        total += check(g, edges)
    print("common guard assignments checked", total)
