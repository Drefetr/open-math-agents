"""Direct checks for TipTransfers. Standard library only."""
from functools import lru_cache
from itertools import combinations
from random import Random
from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph


def safe(S, F):
    return all(not e <= S for e in F)


def direct(g):
    bans = conflicts(g)
    return max(len(S) for S in subs(g) if safe(S, bans))


def copy(g):
    return {v: g[v].copy() for v in g}


def cut(g, x, y):
    g[x].remove(y)
    g[y].remove(x)


def site(g, points):
    v = add(g)
    for u in points:
        edge(g, u, v)


def trial(rng, marked_row):
    X, B, D = {0, 1}, {2, 3, 4, 5}, {6, 7}
    pairs = [(2, 3), (4, 5)]
    g = graph(9, [(0, 2), (1, 4), (6, 2), (6, 3)])
    if marked_row:
        for x, y in [(6, 7), (6, 8), (7, 8)]:
            edge(g, x, y)
    for x, y in combinations(g, 2):
        if x in X and y not in B or {x, y} <= B or {x, y} <= D:
            continue
        common = g[x] & g[y]
        if rng.random() < .47 and not any(g[u] & common for u in common):
            edge(g, x, y)
    W = set(g)-B
    old = conflicts(g)
    clear = lambda R: all(g[v] & D and not g[v] & R & D for v in R & D)
    c = max(direct(g), 2+max(len(S) for S in subs(g) if safe(S, old) and clear(S)))
    rows = [D | {x} for x in X]
    available = lambda F, R: {b for b in B if safe(R | {b}, F)}
    removals = {e: [(v, rng.choice(e)) for v in g[e[0]] & g[e[1]]] for e in pairs}
    isolated = {}
    for e in pairs:
        h = copy(g)
        for v, w in removals[e]:
            cut(h, v, w)
        edge(h, *e)
        isolated[e] = conflicts(h)
    lost, marked, checked = 0, 0, 0
    for selected in subs(pairs):
        h = copy(g)
        for e in selected:
            for v, w in removals[e]:
                marked += bool(g[v] & g[w])
                cut(h, v, w)
            edge(h, *e)
        f = rng.choice([1, 2])
        for row in rows+[D]*f:
            site(h, row)
        bans = conflicts(h)
        estimate, passes = 0, True
        for R in subs(W):
            if not safe(R, bans):
                lost += safe(R, old)
                continue
            assert safe(R, old)
            A = available(old, R)
            now = available(bans, R)
            u = sum(all(g[v] & row and not g[v] & row & R
                        for v in row & R) for row in rows)
            value = max(len(I) for I in subs(now)
                        if not any(set(e) <= I for e in selected))
            estimate = max(estimate, len(R)+u+f*clear(R)+value)
            gamma = 0
            for e in selected:
                # Evaluate each change in isolation, ignoring newly bare
                # edges in W that may regain support in the full output.
                candidates = {b for b in e if all(not a <= R | {b}
                              for a in isolated[e] if b in a)}
                gamma += bool(candidates)-len(A.intersection(e))
            assert len(A)+gamma == value
            sigma = c-len(R)-u-len(A)
            assert sigma >= 0
            passes &= gamma+f*clear(R) <= sigma
            checked += 1
        actual = direct(h)
        assert estimate == actual and passes == (actual <= c)
    return checked, marked, lost


def independent_rank(g):
    assert triangle_free(g)

    @lru_cache(None)
    def solve(S):
        if not S:
            return 0
        leaf = min(S, key=lambda v: len(g[v] & S))
        if len(g[leaf] & S) <= 1:
            return 1+solve(S-g[leaf]-{leaf})
        u = max(S, key=lambda v: len(g[v] & S))
        return max(solve(S-{u}), 1+solve(S-g[u]-{u}))
    return solve(frozenset(g))


def block():
    core = graph(10, [(i+off, (i+1) % 5+off) for off in (0, 5) for i in range(5)]
                 + [(1, 6), (1, 9), (6, 4), (4, 8), (9, 3)])
    B = {0, 2, 5, 7}
    assert independent_rank(core) == 4
    for off in (0, 5):
        for endpoint in (0, 2):
            h = copy(core)
            cut(h, off+1, off+endpoint)
            edge(h, off, off+2)
            assert independent_rank(h) == 5
    g = copy(core)
    X, D, leaves = [], set(), set()
    for b in sorted(B):
        x = add(g)
        X.append(x)
        edge(g, b, x)
        for _ in range(2):
            d = add(g)
            D.add(d)
            edge(g, x, d)
    for i in set(core)-B:
        guard, d = add(g), add(g)
        edge(g, i, guard)
        edge(g, guard, d)
        D.add(d)
        leaves.add(guard)
    for i, j in combinations(B, 2):
        for _ in range(4):
            d, leaf = add(g), add(g)
            edge(g, d, i)
            edge(g, d, j)
            edge(g, d, leaf)
            D.add(d)
            leaves.add(leaf)
    assert independent_rank(g) == 42
    assert independent_rank({v: g[v]-D for v in set(g)-D}) == 34
    assert len(B | leaves) == 34
    assert all(len(g[x] & g[y]) >= 4 for x, y in combinations(B, 2))
    # Both opposing records at the common tip of the first pair.
    common = g[0] & g[2]
    # Take the two owner leaves per owner, the six guard ends, and
    # the personal leaves in place of all common tips.
    personal = {v for v in leaves if not g[v] & set(core)}
    noncore = (D-set().union(*(g[v] for v in personal))) | personal
    for released, helper in [(0, 3), (2, 4)]:
        maximum = noncore | {1, helper, 5, 7}
        assert len(maximum) == 42 and all(not g[v] & maximum for v in maximum)
        R = maximum-B
        assert R & common == {1} and g[released] & R == {1}
        assert {v for v in B if not g[v] & R} == {5, 7}
        assert len(R & D) >= 8
    for i in (0, 5):
        for z in g[i] & g[i+2]:
            cut(g, z, i+2)
        edge(g, i, i+2)
    assert independent_rank(g) == 42
    for x in X:
        site(g, {x} | (D-g[x]))
    for _ in range(6):
        site(g, D)
    assert independent_rank(g) == 42
    site(g, D)
    assert independent_rank(g) == 43
    print("Dense block: 4 single changes fail, 10 sites fit, 11 exceed cap")


if __name__ == "__main__":
    rng = Random(151)
    totals = list(map(sum, zip(*(trial(rng, i % 2) for i in range(36)))))
    print("144 rank comparisons: exterior rows, marked cuts, lost rows", totals)
    assert all(totals)
    block()
