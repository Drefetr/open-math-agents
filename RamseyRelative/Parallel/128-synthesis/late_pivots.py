"""Actual-support checks for LatePivots. No Ramsey tables."""
from itertools import combinations
from random import Random

from repeated_opening import links, safe


def attempt(G, H, A, T, retired, K):
    assert safe(T, H)
    load, blocked, used, spines = {}, set(), set(), {}
    for x in sorted(A):
        if any(G.get(frozenset((x, v))) == set() for v in T):
            blocked.add(x)
            used.add(x)
            continue
        edges = [e for e in H if e <= T and x in G[e]]
        if not edges:
            continue
        blocked.add(x)
        spines[x] = edges[0]
        available = [z for e in edges for z in G[e]-{x}-retired
                     if load.get(z, 0) < K]
        if available:
            z = min(available)
            assert z not in T
            used.add(x)
            load[z] = load.get(z, 0)+1
    D = {z for z in load if load[z] == K}
    left = blocked-used-retired-D
    charged = {spines[x] for x in left}
    assert len(charged) == len(left)
    for e in charged:
        assert H[e] and H[e] <= D and len(G[e] & left) == 1
    return D, charged


def fans(k):
    # Private label per edge, one search tip. Reduced local capacity.
    A = set(range(k))
    z = k
    T = set(range(k+1, 3*k+1))
    edges = []
    for x in A:
        u = k+1+2*x
        edges.extend([(u, u+1), (u, x), (u+1, x), (u, z), (u+1, z)])
    G = links(edges, A | T | {z})
    H = links(edges, T | {z})
    D, lost = attempt(G, H, A, T, set(), 2)
    assert D == {z} and len(lost) == k-2
    assert all(not links(edges, T)[e] for e in lost)
    # Reuse the same label as well. One possible extra tip for k records.
    edges = [(u, 0 if v in A else v) for u, v in edges]
    G = links(edges, T | {0, z})
    assert all(G[e]-{0} == {z} for e in H if e <= T)
    assert all(safe(set(e), H) for e in H if e <= T)
    assert len([e for e in H if e <= T]) == k


def run():
    rng = Random(997)
    A, T, Z = set(range(7)), set(range(7, 13)), set(range(13, 16))
    total = 0
    for _ in range(250):
        # A and Z tip edges in a matching on T.
        E = [(7, 8), (9, 10), (11, 12)]
        for u, v in E.copy():
            for z in {rng.choice(sorted(Z))} | {w for w in A | Z if rng.random() < .3}:
                E.extend([(u, z), (v, z)])
        G = links(E, A | T | Z)
        H = links(E, T | Z)
        D, lost = attempt(G, H, A, T, {rng.choice(sorted(A))}, 1)
        after = links(E, T | (Z-D))
        assert all(not after[e] for e in lost)
        total += len(lost)
    assert total > 0
    for k in (5, 19, 80):
        fans(k)
    # Exact thinning probability for a tip in a different round.
    masks = range(1 << 6)
    for i, j in combinations(range(6), 2):
        assert sum(bool(m >> i & 1) and not (m >> j & 1) for m in masks) == 16
    print(total, "random lost edges. Fan, reuse and round thinning checks passed.")


if __name__ == "__main__":
    run()
