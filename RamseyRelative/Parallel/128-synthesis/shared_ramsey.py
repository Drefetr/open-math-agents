"""Direct graph and factored checks of SharedRamsey. Standard library."""
from collections import Counter
from itertools import combinations, product
from random import Random
from candidate_reset import safe
from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced


def rank(g):
    # Branch only on actual forbidden sets.
    from functools import lru_cache
    bans = conflicts(g)

    @lru_cache(None)
    def visit(W):
        for b in bans:
            if b <= W:
                return max(visit(W-{v}) for v in b)
        return len(W)
    return visit(frozenset(g))


def test(rng, counts):
    X = {0, 1, 2}
    P = [{3, 4}, {5, 6}]
    g = graph(9, [])
    # Arbitrary old edges respecting the two independent rows.
    for x, y in combinations(g, 2):
        if any({x, y} <= X | p for p in P):
            continue
        common = g[x] & g[y]
        if rng.random() < .42 and all(not common & g[t] for t in common):
            edge(g, x, y)
    bans = conflicts(g)
    selections = [S for S in subs(g) if safe(S, bans)]
    c = max(map(len, selections))
    prices = [c-max(len(S-X-p) for S in selections) for p in P]
    old = [(0, 1), (1, 2)]
    triples = [{x, y, z} for x, y in old for z in g[x] & g[y]]
    # Test the placement expectation on the three nonroot positions.
    bills = []
    for centre in X:
        bills.append(len(set().union(*(g[centre] & g[t] for t in X-{centre}))))
    assert sum(bills) <= 3*sum(len(g[v] & X) >= 2 for v in set(g)-X)
    for use_roots in (False, True):
        if min(prices) < 2:
            continue
        for Y in [set().union(*(t-X for t in triples)),
                  min((Z for Z in subs(g) if all(Z & t for t in triples)), key=len)]:
            h = induced(g, set(g)-Y)
            for x, y in old:
                if {x, y}.isdisjoint(Y):
                    edge(h, x, y)
            groups = [[], []]
            for i, price in enumerate(prices):
                row = (P[i] | ({2*i} if use_roots else set()))-Y
                for _ in range(price-2+int(use_roots)):
                    v = max(h)+1
                    h[v] = set()
                    groups[i].append(v)
                    for x in row:
                        edge(h, v, x)
            for x, y in product(*groups):
                edge(h, x, y)
            assert {b for b in conflicts(h) if len(b) == 3} == {
                b for b in bans if len(b) == 3 and not b & Y}
            assert rank(h) <= c
            counts['rooted' if use_roots else 'separate'] += 1
            counts['deleted tips'] += bool(Y-X)
            counts['deleted labels'] += bool(Y & X)
            counts['marked hosts'] += any(len(b) == 3 for b in bans)


def table(counts):
    # Small exact instance of (6). Build real path and switch vertices
    # but optimize level by level rather than enumerating the entire graph.
    D = set(range(5))
    X, L, R = {0}, {1, 2}, {3, 4}
    deficit = {S: max(0, 2-len(S & X)-min(len(S & L), len(S & R)))
               for S in subs(D)}
    F = {S: len(D)-len(S)-d for S, d in deficit.items()}
    g = graph(len(D), [])
    levels = []
    J = 0

    def tree(opts):
        nonlocal J
        if len(opts) < 2:
            return
        u, v = add(g), add(g)
        edge(g, u, v)
        J += 1
        for root, child in [(u, opts[::2]), (v, opts[1::2])]:
            for o in child:
                edge(g, root, o)
            tree(child)

    for j in range(1, max(F.values())+1):
        before = set(g)
        allowed = [S for S in F if F[S] >= j]
        opts = []
        for A in allowed:
            if any(A < B for B in allowed):
                continue
            v = add(g)
            opts.append(v)
            for x in D-A:
                u, w = add(g), add(g)
                edge(g, v, u)
                edge(g, u, w)
                edge(g, w, x)
                J += 1
        tree(opts)
        levels.append(set(g)-before)
    assert all(not g[v] & g[w] for v in g for w in g[v])
    assert all(not g[v] & g[w] for v, w in combinations(D, 2))

    # Direct maximum independent set by vertex branching on each level.
    from functools import lru_cache

    @lru_cache(None)
    def alpha(W):
        if not W:
            return 0
        v = max(W, key=lambda x: len(g[x] & W))
        if not g[v] & W:
            return len(W)
        return max(alpha(W-{v}), 1+alpha(W-{v}-g[v]))

    for S, d in deficit.items():
        banned = set().union(*(g[x] for x in S))
        actual = len(S)+sum(alpha(frozenset(U-banned)) for U in levels)
        assert actual == J+len(D)-d
        counts['table traces'] += 1


if __name__ == '__main__':
    rng = Random(2805)
    stats = Counter()
    for _ in range(72):
        test(rng, stats)
    table(stats)
    print(dict(stats))
