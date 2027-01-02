"""Direct graph and two-budget checks. No Ramsey order enumeration."""
from itertools import combinations
from random import Random


def subsets(n):
    for j in range(n+1):
        yield from combinations(range(n), j)


def union(rows, S):
    return set().union(*(rows[i] for i in S))


def graph_control(m):
    g = {}

    def add(neighbours=()):
        x = len(g)
        g[x] = set(neighbours)
        for v in g[x]:
            g[v].add(x)
        return x

    add()
    add([0])
    colour = [0, 1]
    for t in range(2, m):
        old = [g[x].copy() for x in g]
        copies = [add(row) for row in old]
        add(copies)
        colour = colour+colour+[t]
    q = len(g)
    classes = [{x for x in g if colour[x] == j} for j in range(m)]
    leaves = {add([v]) for v in range(q)}
    x = add()
    y = add([x])
    classes[0].add(x)
    classes[1].add(y)
    terminals = [add(row) for row in classes]
    relays = [add() for _ in range(m-1)]
    pins = {add([v]) for v in relays}
    assert not any(g[u] & g[v] for u in g for v in g[u])
    c = q+m

    def check_rank(active, expected):
        # Fix all sites/terminals. Each J-pendant pair contributes at most
        # one, and taking the pendants always attains the bound.
        best = 0
        for S in subsets(m):
            used = {active[i] for i in S}
            available = [v for v in [x, y] if not used & g[v]]
            tail = pins | (set(relays) & g.keys())
            degree_one = {v for v in tail if not g[v] & used}
            # Only the original relay matching can remain on this tail.
            choices = {v for v in degree_one if v in pins}
            choices |= {v for v in degree_one if v not in pins and not g[v] & choices}
            assert all(len(g[v] & degree_one) <= 1 for v in degree_one)
            selection = used | leaves | choices | set(available[:1])
            assert not any(g[v] & selection for v in selection)
            best = max(best, len(selection))
        assert best == expected

    check_rank(terminals, c+m-1)
    initial = len(g)-m
    for v in terminals+relays:
        for w in g.pop(v):
            g[w].remove(v)
    # Keep fresh integer names when the original graph has holes.
    sites = []
    for j, row in enumerate(classes):
        site = max(g)+1
        g[site] = row | pins
        for w in g[site]:
            g[w].add(site)
        sites.append(site)
    assert len(g) == initial+1
    assert not any(g[u] & g[v] for u in g for v in g[u])
    check_rank(sites, c)
    return q, c


def circuits():
    rng = Random(151)
    wins = 0
    for _ in range(200):
        n = 7
        d = rng.randrange(1, 4)
        requests = [{i for i in range(5) if rng.randrange(4) == 0} for _ in range(n)]
        # Each of six terminals has two independent tests to collect.
        tests = [{i for i in range(12) if rng.randrange(5) == 0} for _ in range(n)]
        ok, deficient = set(), set()
        for S in subsets(n):
            relay = len(union(requests, S))
            active = union(tests, S)
            terms = sum({2*i, 2*i+1} <= active for i in range(6))
            if len(S) > relay:
                deficient.add(S)
            if len(S) <= relay+max(0, terms-d):
                ok.add(S)
        for S in deficient:
            if all(T in ok for T in subsets_of(S)):
                wins += 1
                J = min((T for T in subsets_of(S) if T in deficient), key=len)
                assert len(J) == len(union(requests, J))+1
                assert all(T in ok and (T == J or T not in deficient) for T in subsets_of(J))
    assert wins
    return wins


def subsets_of(S):
    for i in range(len(S)+1):
        yield from combinations(S, i)


def repeated():
    for m in range(2, 10):
        for b in range(1, m+1):
            d = 3
            guards = [{(i+j) % m for j in range(b)} for i in range(2*(d+b))]
            for S in subsets(m):
                tested = sum(bool(guards[i] & set(S)) and bool(guards[i+1] & set(S))
                             for i in range(0, len(guards), 2))
                assert len(S) <= m-b+max(0, tested-d)


if __name__ == "__main__":
    print("graph controls (contact order, output cap)", [graph_control(m) for m in range(2, 7)])
    print("successful sublists", circuits())
    repeated()
