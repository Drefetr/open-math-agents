"""Check mixed conditional prices and compression on actual graphs."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe
from two_tables import subsets


def tau(edges, X):
    active = [e for e in edges if e <= X]
    return min(len(S) for S in subsets(X) if all(S & e for e in active))


def retain(H, P, L, R):
    W = set()
    for edges in H.values():
        Z = set()
        count = 0
        for e in sorted(edges, key=lambda f: (len(f), sorted(f))):
            if not Z & e:
                Z.update(e)
                count += 1
                if count == max(L, R):
                    break
        W.update(Z)
        if count < L:
            for x in Z:
                W.update(sorted({y for e in edges if x in e for y in e-Z})[:L])
    for tips in P.values():
        W.update(sorted(tips)[:L])
    return W


def trial(rng):
    V = set(range(rng.randint(5, 9)))
    D = set(range(rng.randint(1, 3)))
    U = V-D
    edges = []
    for e in combinations(V, 2):
        if rng.random() < .45:
            G = links(edges+[e], V)
            if not any(f <= L for L in G.values() for f in G):
                edges.append(e)
    G, F = links(edges, V), links(edges, U)
    original = [S for S in subsets(V) if safe(S, G)]
    C = max(map(len, original))
    choices = subsets(U)
    intrinsic = [S for S in choices if safe(S, F)]
    s = max(map(len, intrinsic))
    conflicts = {e for e, tips in G.items() if not tips}
    conflicts.update(e | {v} for e, tips in G.items() for v in tips)
    mixed = [e for e in conflicts if e & D and e & U and safe(e & U, F)]
    H = {x: {e & U for e in mixed if e & D == {x}} for x in D}
    P = {frozenset(pair): {v for e in mixed if e & D == set(pair) for v in e & U}
         for pair in combinations(D, 2)}
    req = []
    projections = 0
    for J in subsets(D):
        if not J or not safe(J, G):
            continue
        d = C-max(len(S-J) for S in original if J <= S)
        M = [e for e in mixed if e & D <= J]
        E = {e & U for e in M}
        assert tau(E, U) >= d-(C-s)
        assert all(len(S)-tau(E, S) <= C-d for S in intrinsic)
        for S in intrinsic:
            assert safe(S | J, G) == (tau(E, S) == 0)
        req.append((J, d, E))
        # Each projected neighbourhood hits every retained trace.
        if len(M) <= 7:
            for pr in product(*[list(product(e & D, e & U)) for e in M]):
                N = {y for x, y in pr if x in J}
                assert all(N & e for e in E)
                projections += 1
    R = max(d for J, d, E in req)
    W = retain(H, P, R, R)
    for J, d, E in req:
        assert tau(E, W) >= d-(C-s)
        for X in subsets(W):
            if len(X) < R and all(X & e for e in E if e <= W):
                assert all(X & e for e in E)
    # A second run with small cutoff, keeping the full pair-tip sample.
    L = 1
    small = retain(H, P, L, R)
    small.update(v for tips in P.values() for v in tips)
    for J, d, E in req:
        if d > L and len(set.union(set(), *(P[f] for f in P if f <= J))) < d:
            # Controls need not meet the first-failure price (5).
            if tau(E, U) < 2*len(D)*(d-1)+d:
                continue
        assert tau(E, small) >= d-(C-s)
    count = bad = 0
    for T in choices:
        if W <= T and len(T) == s:
            assert all(len(T)-tau(E, T) <= C-d for J, d, E in req)
            count += 1
            bad += not safe(T, F)
    return projections, count, bad


def tripartite(k):
    b = 3*k
    parts = [set(range(i*b, (i+1)*b)) for i in range(3)]
    X, Y, Z = parts
    V = X | Y | Z
    edges = [e for A, B in combinations(parts, 2) for e in product(A, B)]
    D = set(sorted(Z)[:k])
    labels = Z-D
    W = set(sorted(X)[:2*k]+sorted(Y)[:2*k])
    ground = links(edges, V-D)
    assert safe(W, ground)
    assert all(not safe(W | {v}, ground) for v in labels)
    for A in (V-set(sorted(Z)[:2*k]), V-D, V):
        graph = links(edges, A)
        assert all(graph.values())
        assert all(safe((S | T) & A, graph) for S, T in combinations(parts, 2))
        assert all(not safe(set(t), graph) for t in product(X, Y, Z & A))


if __name__ == "__main__":
    rng = Random(151)
    counts = tuple(map(sum, zip(*(trial(rng) for _ in range(160)))))
    assert min(counts) > 0
    for k in (1, 2, 5):
        tripartite(k)
    print("160 trials, projections, completions, unsafe completions:", counts)
    print("Tripartite controls passed")
