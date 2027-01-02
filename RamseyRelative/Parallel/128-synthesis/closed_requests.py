"""Direct controls for ClosedRequests. No Ramsey-order enumeration."""
from itertools import combinations
from random import Random

from contact_tables import add, edge, subs, triangle_free
from heavy_wiring import graph
from remote_tips import triangles
from return_joins import induced


def close(B, requests):
    S = set(B)
    while True:
        T = S.union(*(requests[x] for x in S if x in requests))
        if S == T:
            return S
        S = T


def independent(S, edges):
    return all(not e <= S for e in edges)


def rank(S, edges):
    parts = [{x} for x in S]
    for e in edges:
        if e <= S:
            joined = set.union(*(p for p in parts if p & e))
            parts = [p for p in parts if not p & e]+[joined]
    return len(S)-len(parts)


def abstract():
    rng = Random(151)
    checked = cuts = 0
    for _ in range(150):
        P = set(range(rng.randrange(3, 9)))
        A = {x for x in P if rng.random() < .86}
        requests = {x: {x} | {y for y in P if rng.random() < .21} for x in A}
        all_sets = subs(A)
        closed = [J for J in all_sets if all(requests[x] <= J for x in J)]
        rows = {x: {y for y in P if rng.random() < .29} for x in A}
        edges = [{x, y} for x, y in combinations(A, 2) if not rows[x] & rows[y]]
        Q = rng.choice(all_sets)
        cross = [e for e in edges if e & Q and e-Q]
        for B in subs(P):
            if not 1 <= len(B) <= 2:
                continue
            K = close(B, requests)
            assert (K <= A and independent(K, cross)) == any(
                B <= J and independent(J, cross) for J in closed)
            checked += 1
            if K <= A:
                inside = [e for e in edges if e <= K]
                misses = sum(all(not e & cut or e <= cut for e in inside)
                             for cut in subs(K))
                r = rank(K, edges)
                assert misses == 2**(len(K)-r)
                assert len(set().union(*inside)) <= 2*r
                cuts += 1
    return checked, cuts


def physical(t, links):
    L = graph(t, links)
    assert triangle_free(L) and all(L.values())
    g = graph(1, [])
    X = [[add(g) for _ in range(4)] for _ in range(t)]
    expected = set()
    for block in X:
        for x in block:
            edge(g, 0, x)
            edge(g, x, add(g))
    for i, j in links:
        for x, y in zip(X[i], X[j]):
            v = add(g)
            edge(g, x, y)
            edge(g, x, v)
            edge(g, y, v)
            expected.update(frozenset((x, y, z)) for z in (0, v))
    for i, j in combinations(range(t), 2):
        endpoints = set()
        for _ in range(t):
            u, v = add(g), add(g)
            endpoints.update((u, v))
            edge(g, u, v)
            for x, y in zip(X[i], X[j]):
                edge(g, x, u)
                edge(g, y, v)
        assert len(endpoints) == 2*t

    assert triangles(g) == expected
    assert all(not set.intersection(*(g[x] for x in T)) for T in expected)
    W = set(g)-g[0]-{0}
    assert all(not g[u] & g[v] for u in W for v in g[u] & W)
    out = induced(g, W)
    D = {}
    for block in X:
        for x, y in zip(block, block[1:]+block[:1]):
            D[x] = {x, y}
            out[x] = set()
            for v in (g[x] | g[y]) & W:
                edge(out, x, v)
    Q = []
    for i, j in links:
        x, y = X[i][0], X[j][2]
        edge(out, x, y)
        Q.append({x, y})
    assert triangle_free(out) and len(out) == len(g)-1
    for block in X:
        assert set.intersection(*(out[x] & W for x in block))
        for x in block:
            assert close({x}, D) == set(block)
    for x in D:
        for y in g[x] & g[0]:
            assert not independent(close({x, y}, D), Q)
    # Every passing exterior misses the union of requested neighbourhoods.
    # Check every site selection for the smaller instances.
    checked = 0
    if t <= 3:
        for J in subs(D):
            if independent(J, Q):
                U = set().union(*(D[x] for x in J))
                assert (set().union(*(g[x] for x in U)) & W
                        <= set().union(*(out[x] for x in J)))
                assert len(U) > len(J) or all(not g[x] & U for x in U)
                checked += 1
    return len(g), len(out), checked


def contractions():
    # A four-cycle, then a triangle using its quotient vertex,
    # then a parallel pair and a final tree edge.
    edges = [{0, 1}, {1, 2}, {2, 3}, {3, 0},
             {1, 4}, {4, 5}, {5, 3}, {2, 6}, {5, 6}, {6, 7}]
    clashes = [{0, 2}, {4, 6}, {7, 8}]
    count = 0
    for J in subs(range(len(edges))):
        if independent(J, clashes):
            assert rank(set(range(8)), [edges[i] for i in J]) == len(J)
            count += 1
    return count


if __name__ == "__main__":
    print("contraction selections", contractions())
    print("closure and cut counts", abstract())
    for t in (2, 3, 5, 7):
        links = [(i, i+1) for i in range(t-1)]
        if t >= 5:
            links.append((t-1, 0))
        print("input, output, selections", physical(t, links))
