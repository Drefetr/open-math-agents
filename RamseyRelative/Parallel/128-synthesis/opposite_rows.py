"""Check opposite rows on actual hosts, including safe rows with edges."""
from itertools import combinations
from random import Random
from repeated_opening import links, safe, rank
from exchange_circuits import subsets


def check(V, edges, P, F, left, right):
    G = links(edges, V)
    old = [T for T in subsets(V) if safe(T, G)]
    N = {x: {v for v in V if frozenset((x, v)) in G} for x in P}
    D = {x: N[x] | {y for y in P-{x} if not N[x] & N[y]} for x in F}
    z = {x: len(V)+x for x in F}
    out = edges + [(z[x], v) for x in F for v in D[x]]
    H = V | set(z.values())
    best = max(len(S)+sum(all(N[x] & N[y] for y in S & P-{x})
                          for x in S & F) for S in old)
    assert best == rank(links(out, H), H)
    l = {2*len(V)+i: row for i, row in enumerate(left)}
    j = {2*len(V)+len(l)+i: row for i, row in enumerate(right)}
    for i, row in l.items():
        assert safe(row, G) and all(not row & d for d in D.values())
        out.extend((i, v) for v in row | set(z.values()))
    for i, row in j.items():
        assert safe(row, G) and not row & P and all(not row & n for n in N.values())
        out.extend((i, v) for v in row | P)
    cross = [(a, b) for a in l for b in j if not l[a] & (P | j[b])]
    out.extend(cross)
    K = H | set(l) | set(j)
    graph = links(out, K)
    assert all(bool(graph[e]) == bool(G[e]) for e in G)
    assert not any(e <= tips for e in graph for tips in graph.values())

    def passes(T, row):
        inner = [e for e in G if e <= row]
        return not T & (row-set().union(*inner)) and not any(e <= T for e in inner)

    for A in subsets(l):
        for B in subsets(j):
            if not A and not B or any(a in A and b in B for a, b in cross):
                continue
            veto = P if A and B else P-F if B else set()
            pred = max(len(T) for T in old if not T & veto
                       and all(passes(T, l[i]) for i in A)
                       and all(passes(T, j[i]) for i in B))
            direct = max(len(X) for X in subsets(H) if safe(X | A | B, graph))
            assert direct == pred
            best = max(best, pred+len(A)+len(B))
    assert rank(graph, K) == best
    return best


if __name__ == "__main__":
    rng = Random(151)
    count = 0
    for _ in range(40):
        V = set(range(6))
        P = {0, 1}
        F = {0} if rng.random() < .5 else P
        edges = [(a, b) for a, b in combinations(V, 2) if b > 1 and rng.random() < .33]
        G = links(edges, V)
        if any(e <= tips for e in G for tips in G.values()):
            continue
        N = {x: {v for v in V if frozenset((x, v)) in G} for x in P}
        D = {x: N[x] | {y for y in P-{x} if not N[x] & N[y]} for x in F}
        L = [T for T in subsets(V-set.union(*D.values())) if safe(T, G)]
        R = [T for T in subsets(V-P-set.union(*N.values())) if safe(T, G)]
        check(V, edges, P, F, rng.choices(L, k=2), rng.choices(R, k=2))
        count += 1
    check(set(range(5)), [(2, 3), (3, 4), (2, 4)], {0, 1}, {0},
          [{2, 3}, {0}], [{3, 4}, {2}])
    # One edge plus K(2,1), testing the disjoint and shared repeated rows.
    for j, result in [(3, 4), (2, 6)]:
        assert check(set(range(5)), [(0, 1), (2, 4), (3, 4)], {0}, {0},
                     [{2}]*2, [{j}]*2) == result
    print(count, "hosts plus marked, disjoint and overlapping row checks passed.")
