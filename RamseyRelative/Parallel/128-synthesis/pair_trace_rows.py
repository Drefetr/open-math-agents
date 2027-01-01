"""Small direct and factored checks for PairTraceRows."""
from itertools import combinations
from random import Random
from candidate_reset import compatible, safe
from contact_tables import add, edge, rank, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from trace_anchors import install


def direct(rng):
    P, X = {0, 1}, set(range(4, 10))
    G = graph(10, [(0, 2), (1, 3), (4, 5), (4, 6), (5, 6)])
    for a, b in combinations(X, 2):
        common = G[a] & G[b]
        if rng.random() < .37 and all(not G[w] & common for w in common):
            edge(G, a, b)
    bans = conflicts(G)
    old = [s for s in subs(G) if safe(s, bans)]
    c = max(map(len, old))
    red = {x for x in X if rng.randrange(2)}
    lists = {}
    for i in P:
        lists[i] = []
        for colour in (red, X-red):
            S = set()
            for x in rng.sample(sorted(colour), len(colour)):
                if safe(S | {x}, bans):
                    S.add(x)
            lists[i].append(S)
    for Y in (set(), {rng.choice(sorted(X))}):
        H = install(G, Y, [(G[i] | (P-{i}) | lists[i][1])-Y for i in sorted(P)])
        for i in P:
            for x in lists[i][0]-Y:
                edge(H, i, x)
        f = conflicts(H)
        assert all(len(e-set(G)) <= 1 for e in f)
        restored = (conflicts({x: G[x]-Y for x in set(G)-Y})-bans)-f
        actual = max(len(s)+sum(safe(s | {v}, f) for v in [10, 11])
                     for s in old if not s & Y and safe(s, f))
        bad = []
        pair_only = False
        for i in P:
            rows = [L-Y for L in lists[i]]
            for s in old:
                if s & Y or s & P != {i} or len(s) != c:
                    continue
                if all(compatible(G, L, s) for L in rows):
                    bad.append(s)
                elif not any(not G[v] & L for L in rows for v in s & L):
                    pair_only = True
        assert actual <= c+bool(bad)
        if not Y:
            assert (actual > c) == bool(bad)
        yield (actual > c, pair_only, bool(restored))


def realization():
    G = graph(4, [(0, 1), (0, 2), (1, 2), (1, 3)])
    U = set(G)
    bans = conflicts(G)
    allowed = [{0, 1}, {0, 3}]
    m = 3
    J = 0
    for _ in range(m):
        left, right = add(G), add(G)
        edge(G, left, right)
        for option_set, end in zip(allowed, (left, right)):
            z = add(G)
            edge(G, z, end)
            for u in U-option_set:
                a, b = add(G), add(G)
                edge(G, z, a)
                edge(G, a, b)
                edge(G, b, u)
                J += 1
    f = conflicts(G)
    assert bans == {e for e in f if e <= U}
    assert all(e <= U or len(e) == 2 for e in f)
    values = {}
    for s in subs(U):
        if not safe(s, bans):
            continue
        rest = set(G)-U-set().union(*(G[x] for x in s))
        values[s] = len(s)+rank(G, rest)
        assert values[s] == len(s)+J+m+m*any(s <= A for A in allowed)
    assert {s for s in values if values[s] == max(values.values())} == set(map(frozenset, allowed))
    return len(values)


def shadow(g):
    h = {x: g[x].copy() for x in g}
    apex = add(h)
    for x in g:
        z = add(h)
        edge(h, apex, z)
        for v in g[x]:
            edge(h, z, v)
    return h


def separation():
    # Factor the options and paths as in (2). Check all base traces
    # for two adjacent edges, including the extra maxima meeting D.
    F = graph(3, [(0, 1), (1, 2)])
    S, D = gadgets(F)
    bans = conflicts(F)
    a = len(S[0])
    m = len(F)-a+1
    top = []
    for T in subs(F):
        if not safe(T, bans):
            continue
        value = len(T)+m*any(T-D <= s for s in S)
        assert value <= a+m
        if value == a+m:
            top.append(T)
    assert any(T & D for T in top)
    assert {T for T in top if not T & D} == set(map(frozenset, S))

    F = shadow(shadow(graph(2, [(0, 1)])))
    X = set(F)
    assert len(X) == 11 and triangle_free(F)
    # Any cover left by singleton nominations must contain an odd cycle.
    covers = 0
    for B in subs(X):
        if any(F[x]-B for x in X-B):
            continue
        covers += 1
        colour = {}
        for v in B:
            if v not in colour:
                colour[v] = 0
                todo = [v]
                while todo:
                    w = todo.pop()
                    for u in F[w] & B:
                        if u not in colour:
                            colour[u] = 1-colour[w]
                            todo.append(u)
        assert any(colour[v] == colour[u] for v in B for u in F[v] & B)
    S, D = gadgets(F)
    bans = conflicts(F)
    assert safe(X, bans) and safe(D, bans)
    for T in S:
        assert safe(T, bans) and not compatible(F, X, T)
        missing = {d for d in D if not (T & (F[d]-X))}
        assert len(missing) == 1
        for d in D:
            assert (len(T & F[d] & X) == 2) == (d in missing)
    return covers, len(S)


def gadgets(F):
    edges = [{x, y} for x in list(F) for y in F[x] if x < y]
    D, A = set(), []
    for e in edges:
        d, a = add(F), add(F)
        D.add(d)
        A.append(a)
        for u in e | {a}:
            edge(F, d, u)
    return [e | (set(A)-{a}) for e, a in zip(edges, A)], D


if __name__ == "__main__":
    rng = Random(151)
    cases = [z for _ in range(48) for z in direct(rng)]
    print("Cases, excess, pair-only tests, restored supports:", len(cases), *map(sum, zip(*cases)))
    assert all(any(col) for col in zip(*cases))
    print("Conditional ranks:", realization())
    print("Covers and marked requests:", separation())
