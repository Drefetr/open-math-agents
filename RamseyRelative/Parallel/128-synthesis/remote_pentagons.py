"""Local checks for the pentagon obstruction. No Ramsey order search."""
from itertools import combinations, product
from collections import deque


def subsets(xs):
    for size in range(len(xs)+1):
        for sub in combinations(xs, size):
            yield set(sub)


def check(s):
    g = {}

    def point():
        g[len(g)] = set()
        return len(g)-1

    def join(x, y):
        g[x].add(y)
        g[y].add(x)

    def independent(S):
        return all(not g[x] & S for x in S)

    blocks = []
    pairs = set()
    for _ in range(s):
        cycle = [point() for _ in range(5)]
        i, z, j, e, d = cycle
        for a in range(5):
            join(cycle[a], cycle[a-1])
        P = [(point(), point()) for _ in range(5)]
        for u, v in P:
            join(u, v)
            pairs.update([u, v])
        for k, b in product([1, 2], [0, 1]):
            join(P[0][b], P[k][1-b])
        for x, k, b in [(i, 0, 0), (j, 0, 1), (d, 1, 0), (d, 3, 1),
                        (e, 2, 1), (e, 4, 1), (z, 3, 0), (z, 4, 0)]:
            join(x, P[k][1-b])
        blocks.append((cycle, P))

    p, q, r, t = [point() for _ in range(4)]
    join(p, q)
    join(p, r)
    join(q, t)
    guards = set()
    for x in sorted(pairs | {r, t}):
        b = point()
        join(x, b)
        guards.add(b)
    hubs = {point() for _ in range(10*s+3)}
    h = min(hubs)
    for a, b in product(hubs, guards):
        join(a, b)
    join(h, p)
    join(h, q)
    assert len(g) == 35*s+9
    assert {frozenset((x, y, z)) for x in g for y in g[x]
            for z in g[x] & g[y]} == {frozenset((h, p, q))}

    dist = {h: 0}
    queue = deque([h])
    while queue:
        x = queue.popleft()
        for y in g[x]-dist.keys():
            dist[y] = dist[x]+1
            queue.append(y)
    assert {x for x in g if dist[x] == 3} == set().union(*(set(c) for c, _ in blocks))
    assert max(dist.values()) == 3
    assert {x for x in g if g[x] & guards} == pairs | hubs | {r, t}

    menus = []
    for cycle, P in blocks:
        i, z, j, e, d = cycle
        assert g[i]-set(cycle) == {P[0][1]} and g[j]-set(cycle) == {P[0][0]}
        assert g[i] & g[j] == {z}
        vertices = set(cycle) | set(sum(P, ()))
        maximum = {}
        for S in subsets(vertices):
            if not independent(S):
                continue
            assert len(S) <= 6
            if len(S) == 6 and len(S & set(cycle)) == 1:
                maximum[next(iter(S & set(cycle)))] = S
        assert set(maximum) == set(cycle)
        rows = [S for S in subsets(cycle) if independent(S)]
        for A, B in product(rows, repeat=2):
            assert any(not T & (A | B) for T in maximum.values())
        menus.append(list(maximum.values()))

    count = 0
    for choices in product(*menus):
        S = (hubs | {r, t}).union(*choices)
        assert len(S) == 16*s+5 and independent(S)
        count += 1
    assert count == 5**s
    print("blocks, order, cap, simultaneous prescriptions", s, len(g), 16*s+5, count)


if __name__ == "__main__":
    for width in (1, 2, 4):
        check(width)
