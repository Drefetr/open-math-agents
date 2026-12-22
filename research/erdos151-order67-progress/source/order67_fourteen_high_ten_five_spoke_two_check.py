"""Labeled replay for two all-P degree-ten highs and two seven-spoke highs."""

from collections import Counter
from itertools import combinations, product


H = frozenset(range(14))
P = (0, 1)
A = (2, 3, 4, 5)
B = (6, 7, 8, 9)
SIDES = A + B
X = (10, 11)
Z = (12, 13)
STATS = Counter()


def connect(graph, u, v):
    graph[u].add(v)
    graph[v].add(u)


def independent(graph, vertices):
    return all(not graph[i] & vertices for i in vertices)


def side_sets(graph):
    for a, b in product(range(3), repeat=2):
        for left, right in product(combinations(A, a), combinations(B, b)):
            if independent(graph, frozenset(left + right)):
                yield left + right


def graphs():
    parents = (None,) + SIDES + X
    for matching in (3, 4):
        base = [set() for _ in H]
        connect(base, *P)
        for a in A:
            connect(base, P[0], a)
        for b in B:
            connect(base, P[1], b)
        for i in range(matching):
            connect(base, A[i], B[i])
        cuts = list(side_sets(base))
        for left, right in product(cuts, repeat=2):
            for adjacent in range(2 if set(left).isdisjoint(right) else 1):
                cut = [set(row) for row in base]
                for x, spoke in zip(X, (left, right)):
                    for i in spoke:
                        connect(cut, x, i)
                if adjacent:
                    connect(cut, *X)
                for leaf_parents in product(parents, repeat=2):
                    if sum(i in SIDES for i in leaf_parents) < 2 * (4 - matching):
                        continue
                    adj = [set(row) for row in cut]
                    for z, center in zip(Z, leaf_parents):
                        if center is not None:
                            connect(adj, z, center)
                    if any(len(adj[i]) < 3 for i in SIDES):
                        continue
                    yield tuple(map(frozenset, adj))
                    if leaf_parents == (None, None):
                        connect(adj, *Z)
                        yield tuple(map(frozenset, adj))


def inspect(graph):
    h = tuple(map(len, graph))
    if any(len(graph[u] & graph[p]) > 2 for p in P for u in H - graph[p] - {p}):
        return
    STATS['graphs'] += 1
    limits = [10, 10] + [9] * 8 + [min(9, 6 + h[i]) for i in X] + [7 + h[i] for i in Z]
    b = list(limits)
    c = [grade - degree for grade, degree in zip(b, h)]

    def fits(mark, support, n, r, centered, cost=None):
        others = H - support - {mark}
        degree = [len(graph[i] & support) for i in others]
        excess = centered + sum(max(0, d - 2) for d in degree)
        if n == 8:
            return excess + sum(cost[i] for i in support) <= 2
        if cost is not None and excess + sum(cost[i] for i in support) > (19 if n == 9 else 36):
            return False
        floor = 52 if n == 9 else 63
        raw = 5 * n + sum(b[i] - 5 for i in support)
        if raw - excess < floor:
            return False
        d = sum(7 - c[i] for i in support) + sum(max(0, 2 - d) for d in degree)
        return d <= 5 * n + 28 - r - floor

    def stars(cost=None):
        return all(fits(p, graph[p], 10, 5, 8, cost) for p in P)

    if not stars():
        return
    STATS['stars'] += 1

    def options(pool, support, maximum):
        available = tuple(i for i in pool if not graph[i] & support)
        yield support
        for i in available:
            yield support | {i}
        if maximum == 2:
            for i, j in combinations(available, 2):
                if j not in graph[i]:
                    yield support | {i, j}

    def grows(mark, cost):
        prior = graph[mark]
        initial = b[mark]

        if initial == 9 and c[mark] == 6:
            # With at most one selected P, a local nine or a ten with at
            # most four high anchors fails raw. The only ten retains all
            # original highs and at least five marked lows, via low swap.
            return any(len(support) == 5 and fits(mark, support, 10, 5, 6, cost)
                       for support in options(H - prior - {mark}, prior, 2))

        seen = set()

        def visit(n, support, r):
            key = n, support, r
            if key in seen:
                return False
            seen.add(key)
            centered = max(0, r + len(support & prior) - 2, 2 * initial - n - 2)
            if n >= 8 and fits(mark, support, n, r, centered, cost):
                return True
            if n == 10:
                return False
            pool = H - support - {mark}
            moves = [(support, r, 1)]
            if n > len(support):
                moves.append((support, max(0, r - 1), 2))
            moves.extend((support - {i}, r, 2) for i in support)
            return any(visit(n + 1, following, count)
                       for kept, count, maximum in moves
                       for following in options(pool, kept, maximum))

        return visit(initial, prior, c[mark])

    def failed_leaf(z, cost):
        if h[z] != 1:
            return False
        center, = graph[z]
        if b[center] != 9:
            return False
        pool = H - graph[center] - {center}
        return not any(independent(graph, t) and fits(z, t, 10, 5, 4, cost)
                       for others in combinations(pool, 3) for t in (frozenset(others + (center,)),))

    for grades in product(*(range(max(6, h[i]), limits[i] + 1) for i in X)):
        for i, value in zip(X, grades):
            b[i] = value
            c[i] = value - h[i]
        cost = [4 if i in P else 5 if (b[i], c[i]) == (9, 6) else 2 if b[i] == 9
                else 3 if b[i] == 8 and h[i] <= 2 else 0 for i in H]
        if not stars(cost):
            continue
        STATS['grades'] += 1
        if not all(grows(i, cost) for i in SIDES + X + Z):
            continue
        STATS['growth'] += 1
        if all((b[i], c[i]) in {(9, 6), (9, 5), (8, 7)} for i in SIDES + X + Z) and any(
            failed_leaf(i, cost) for i in Z
        ):
            STATS['leaves'] += 1
        elif all((b[i], c[i]) == (9, 6) for i in SIDES + X) and all(h[i] == 1 for i in Z) and any(
            graph[i] & set(SIDES) for i in Z
        ):
            STATS['uniqueLeaves'] += 1
        else:
            STATS['residue'] += 1
            print('Residual', graph, tuple(b), tuple(c), flush=True)


if __name__ == '__main__':
    for graph in graphs():
        inspect(graph)
    print(dict(STATS), flush=True)
    assert STATS['residue'] == 0
