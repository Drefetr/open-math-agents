"""Finite checks for IncompleteContacts.md, standard library only."""
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
from math import exp
from random import Random


def subsets(s):
    s = tuple(s)
    for j in range(len(s)+1):
        yield from map(frozenset, combinations(s, j))


def match(points, users, weights):
    owner = {}

    def augment(x, seen):
        for label in users[x]:
            for k in range(weights[label]):
                slot = label, k
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in owner or augment(owner[slot], seen):
                    owner[slot] = x
                    return True
        return False

    return sum(augment(x, set()) for x in points)


def cover(points, users, weights):
    return min(len(points-t) + sum(weights[i] for i in
               set().union(*(users[x] for x in t))) for t in subsets(points))


def test_matching():
    rng = Random(151)
    for _ in range(200):
        weights = [rng.randint(1, 4) for _ in range(5)]
        users = [{i for i in range(5) if rng.randrange(2)} for _ in range(8)]
        s = set(range(len(users)))
        assert match(s, users, weights) == cover(s, users, weights)
    print("200 weighted row systems passed")


def ind(s, edges):
    return all(i not in s or j not in s for i, j in edges)


def test_rounding():
    # At a marked cell, the theorem only uses its allowed numeric
    # contribution. Test all marked subsets on all graphs on five cells.
    v = range(5)
    sets = list(subsets(v))
    b = [6, 9, 12, 15, 18]
    count = 0
    for edges in subsets(combinations(v, 2)):
        adj = [{j for j in v if tuple(sorted((i, j))) in edges} for i in v]
        alpha = max(sum(b[i] for i in s) for s in sets if ind(s, edges))
        c = next(max(col)+1 for q in range(1, 6)
                 for col in product(range(q), repeat=5)
                 if all(col[i] != col[j] for i, j in edges))
        for s in sets:
            for p in ([x//c for x in b],
                      [x//(1+len(a)) for x, a in zip(b, adj)]):
                assert sum(p[i] if adj[i] & s else b[i] for i in s) <= alpha
                count += 1
    print(count, "weighted rounding checks passed")


def test_greedy():
    v = frozenset(range(5))
    sets = list(subsets(v))
    for edges in subsets(combinations(sorted(v), 2)):
        adj = [{j for j in v if tuple(sorted((i, j))) in edges} for i in v]
        deg = max(map(len, adj))

        @lru_cache(None)
        def miss(live, target):
            if not target & live:
                return Fraction(1)
            return sum((miss(live-{x}-adj[x], target) for x in live-target),
                       Fraction(0))/len(live)

        for p in sets:
            assert miss(v, p) <= exp(-len(p)/(2*(deg+1)))
    print("32768 greedy miss probabilities checked by exact recursion")


def physical(h, q, b, p, r):
    assert r % p == 0 and b >= p*(1+max(sum(i in e for e in q) for i in range(h)))
    # Explicit graph. Labels, private points, tips and leaves have distinct ids.
    a = [[('a', i, j) for j in range(r)] for i in range(h)]
    labels = [[('l', i, j) for j in range(b)] for i in range(h)]
    private = [[('p', i, j) for j in range(r-b)] for i in range(h)]
    tips = [('t', j) for j in range(r)]
    leaves = [('f', j) for j in range(r)]
    graph = {}

    def add(x, y):
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)

    for i in range(h):
        for j, x in enumerate(a[i]):
            for y in labels[i]+private[i]:
                add(x, y)
            for z in range(r):
                if z//p == j//p:
                    add(x, tips[z])
    for x, y in zip(tips, leaves):
        add(x, y)
    for i, j in combinations(range(h), 2):
        witness = set()
        for u, x in enumerate(a[i]):
            for v, y in enumerate(a[j]):
                assert bool(graph[x] & graph[y]) == (u//p == v//p)
            assert tips[u] in graph[x] & graph[a[j][u]]
            witness.update([x, a[j][u], tips[u]])
        assert len(witness) == 3*r
    for x in sum(labels, []):
        for y in graph.pop(x):
            graph[y].remove(x)
    for i, j in q:
        for u, x in enumerate(a[i]):
            for v, y in enumerate(a[j]):
                if u//p != v//p:
                    add(x, y)
    assert all(not graph[x] & graph[y] for x in graph for y in graph[x])
    block = {x for row in a for x in row[:p]}
    assert all(not graph[x] & block for x in block)
    alpha = max(len(s) for s in subsets(range(h)) if ind(s, q))
    # Exact independent rank. Leaves dominate their tips, so take all
    # leaves. Branch only on contacts. Add every allowed private point.
    contacts = set(sum(a, []))
    others = set(sum(private, []))

    def rank(rem, available):
        if not rem:
            return len(available)
        x = max(rem, key=lambda v: len(graph[v] & rem))
        rest = rem-{x}
        return max(rank(rest, available),
                   1+rank(rest-graph[x], available-graph[x]))

    assert r+rank(contacts, others) == (h+1)*r-b*(h-alpha)
    print("physical rank, holes and dispersed triangles passed", h, b, p, r)


if __name__ == "__main__":
    test_matching()
    test_rounding()
    test_greedy()
    physical(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3, 1, 4)
    physical(2, [(0, 1)], 4, 2, 6)
    physical(3, [(0, 1), (1, 2)], 6, 2, 8)
