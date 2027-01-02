"""Intrinsic rank comparisons and a factored test on the odd-cycle family."""
from itertools import combinations
from random import Random
from exchange_circuits import subsets
from repeated_opening import links, safe


def check(V, edges, rows, joins):
    old = links(edges, V)
    assert all(safe(R, old) for R in rows.values())
    assert all(not any(e <= rows[i] & rows[j] for e in old) for i, j in joins)
    graph = links(edges+joins+[(i, x) for i, R in rows.items() for x in R], V | set(rows))
    assert all(bool(graph[e]) == bool(old[e]) for e in old)
    assert not any(e <= tips for tips in graph.values() for e in graph)
    bare = {}
    for i, R in rows.items():
        bare[i] = R-set().union(*(e for e in old if e <= R))
        for a, b in joins:
            if i in (a, b):
                bare[i] -= rows[a] & rows[b]
    for T in subsets(V):
        if not safe(T, old):
            continue
        for A in subsets(rows):
            pred = all(not T & bare[i] and not any(e <= T & rows[i] for e in old)
                       for i in A)
            for i, j in joins:
                if {i, j} <= A:
                    K = rows[i] & rows[j]
                    pred &= bool(K) and not T & K
            assert pred == safe(T | A, graph)


def pair_prices(V, edges):
    G = links(edges, V)
    safe_sets = [T for T in subsets(V) if safe(T, G)]
    c = max(map(len, safe_sets))
    N = {i: {v for v in V if frozenset((v, i)) in G} for i in V}
    for i, j in combinations(V, 2):
        K = N[i] & N[j]
        if any(e <= K for e in G):
            continue
        def passes(T, x):
            return all(G[frozenset((x, v))] or v in K for v in N[x] & T) and not any(
                e <= T & N[x] for e in G)
        for x in (i, j):
            d = c-max(len(T) for T in safe_sets if x in T)
            b = sum(not G[frozenset((v, x))] for v in K)
            assert max(len(T) for T in safe_sets if passes(T, x)) <= c-max(0, d-max(0, b-1))
        if K:
            for T in safe_sets:
                if not K & T and passes(T, i) and passes(T, j):
                    assert safe(T | {i, j}, G)


def cycle_family(a, b):
    u = 0
    P = set(range(1, a+b+1))
    sides = []
    for start, n in [(1, a), (a+1, b)]:
        sides.append([{start+i, start+(i+1) % n} for i in range(n)]+[{u, start}])
    E = sides[0]+sides[1]
    tops = [e | f for e in sides[0] for f in sides[1] if not e & f]
    special = {u, a+b+1, a+b+2}
    near = [A-{x} for A in tops for x in A]+[special]

    def passes(R):
        pairs = [e for e in E if e <= R]
        isolates = R-set().union(*pairs)
        return lambda T: not T & isolates and not any(e <= T for e in pairs)

    good = [R for R in subsets(P | {u}) if not any(map(passes(R), tops))]
    assert all(passes(R)(special) for R in good)
    assert all(R & S for R, S in combinations(good, 2))
    R, S = [set.union(*side) for side in sides]
    assert R in good and S in good and R & S == {u}
    assert all(u in T or not passes(R)(T) or not passes(S)(T) for T in near)
    return len(good)


def switches():
    # Check the bonus including the no-compatible-option case on a comb tree.
    for n in range(2, 7):
        V = set(range(n))
        for allowed in subsets(V):
            def gain(chosen):
                losses = sum(i in chosen and any(j > i for j in chosen)
                             for i in range(n-1))
                return len(chosen)-losses-len(chosen-allowed)
            assert max(map(gain, subsets(V))) == int(bool(allowed))


if __name__ == "__main__":
    rng = Random(151)
    count = 0
    V = set(range(6))
    check(V, [(0, 1), (1, 2), (0, 2)], {6: {0, 1}, 7: {1, 2}, 8: {1}}, [(6, 7), (6, 8)])
    for _ in range(100):
        edges = [e for e in combinations(V, 2) if rng.random() < .4]
        old = links(edges, V)
        if any(e <= tips for tips in old.values() for e in old):
            continue
        pool = [R for R in subsets(V) if safe(R, old)]
        rows = {i: rng.choice(pool) for i in range(6, 10)}
        joins = [(i, j) for i in (6, 7) for j in (8, 9)
                 if not any(e <= rows[i] & rows[j] for e in old)]
        check(V, edges, rows, joins)
        pair_prices(V, edges)
        count += 1
    switches()
    print(count, "hosts passed. Successful individual rows:", cycle_family(5, 5),
          cycle_family(5, 7))
