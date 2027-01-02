"""Physical checks of OverlapPayment. No Ramsey search."""
from itertools import combinations
from random import Random

from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from marked_vertex_returns import safe


def install(H, P, B, labels, edges):
    g = {x: set(R) for x, R in H.items()}
    copy = {i: add(g) for i in sorted(B)}
    site = [add(g) for _ in labels]
    f = {i: i for i in P}
    for i, z in copy.items():
        f[z] = i
        for j in P-{i}:
            if not H[i] & H[j]:
                edge(g, z, j)
    for v, w in edges:
        edge(g, site[v], site[w])
    f.update(zip(site, labels))
    for x in set(f)-P:
        for y in H[f[x]]:
            edge(g, x, y)
    return g, f


def matching(H, A, B):
    mate = {}

    def augment(i, seen):
        for j in A-seen-{i}:
            if H[i] & H[j]:
                continue
            seen.add(j)
            if j not in mate or augment(mate[j], seen):
                mate[j] = i
                return True
        return False
    return sum(augment(i, set()) for i in A & B)


def common(H, P, K):
    return {i for i in P if all(i == j or H[i] & H[j] for j in K)}


def cliques(H, B):
    return [K for K in subs(B) if all(H[i] & H[j] for i, j in combinations(K, 2))]


def independent(labels, edges):
    return [U for U in subs(range(len(labels))) if all(not {x, y} <= U for x, y in edges)]


def physical():
    rng = Random(151)
    checks = strict = tips = 0
    for _ in range(60):
        P = set(range(3))
        H = graph(8, [])
        for x, y in combinations(H, 2):
            common_nbrs = H[x] & H[y]
            if y not in P and rng.random() < .45 and not any(
                    H[z] & common_nbrs for z in common_nbrs):
                edge(H, x, y)
        B = {i for i in P if rng.random() < .85}
        labels = [rng.choice(sorted(P)) for _ in range(4)]
        edges = [(i, j) for i in range(2) for j in range(2, 4)
                 if labels[i] != labels[j] and not H[labels[i]] & H[labels[j]]]
        Ulist = independent(labels, edges)
        g, f = install(H, P, B, labels, edges)
        F, G = conflicts(H), conflicts(g)
        tips += any(len(e) == 3 and e & P for e in F)
        assert F == {e for e in G if e <= H.keys()}
        actual = [S for S in subs(f) if safe(G, S)]
        for T in subs(set(H)-P):
            if not safe(F, T):
                continue
            A = {i for i in P if safe(F, T | {i})}
            surplus = len(A & B)-matching(H, A, B)
            assert surplus == max(len(K)-len(A-common(H, P, K))
                                  for K in cliques(H, A & B))
            strict += surplus < max(map(len, cliques(H, A & B)))
            best = max(len(U) for U in Ulist if all(labels[v] in A for v in U))
            assert len(A)+surplus+best == max(len(S) for S in actual if safe(G, T | S))
            checks += 1
    assert strict and tips
    return checks, strict, tips


def sharp():
    P = set(range(3))
    wins = failures = 0
    for overlaps in subs(list(combinations(P, 2))):
        H = graph(3, [])
        leaves = {i: add(H) for i in P}
        for i in P:
            edge(H, i, leaves[i])
        small = set()
        for k in range(2):
            large = set()
            for i in P:
                x = add(H)
                edge(H, i, x)
                large.add(x)
            if k == 0:
                for i, j in overlaps:
                    x = add(H)
                    edge(H, i, x)
                    edge(H, j, x)
                    large.add(x)
            for _ in range(len(large)-1):
                y = add(H)
                small.add(y)
                for x in large:
                    edge(H, x, y)
        C = len(P)+len(small)+2
        labels = [0, 1, 2]
        edges = [(0, j) for j in (1, 2) if not H[0] & H[j]]
        if not edges:
            continue
        for B in subs(P):
            g, f = install(H, P, B, labels, edges)
            assert all(not g[x] & g[y] for x in g for y in g[x])
            ok = all(len(K)+len(U)-len({labels[v] for v in U}-common(H, P, K)) <= 2
                     for K in cliques(H, B) if K for U in independent(labels, edges))
            # Nonempty site or original selection forces at least one
            # large-shore omission per block. Check the attaining selections.
            cap = C
            for S in subs(f)[1:]:
                if any(g[x] & S for x in S):
                    continue
                T = S | small | {leaves[i] for i in P-{f[x] for x in S}}
                assert all(not g[x] & T for x in T)
                cap = max(cap, len(T))
            assert ok == (cap == C)
            wins += ok
            failures += not ok
    assert wins and failures
    return wins, failures


def shores():
    rng = Random(152)
    n = 0
    for _ in range(450):
        P = set(range(9))
        shores = [set(range(3)), set(range(3, 6))]
        H = graph(9, [])
        for i, j in combinations(P, 2):
            if i in shores[0] and j in shores[1]:
                continue
            if rng.random() < .55:
                x = add(H)
                edge(H, i, x)
                edge(H, j, x)
        t = rng.randrange(1, 4)
        B = {i for i in P if max(sum(j == i or bool(H[i] & H[j]) for j in Q)
                                  for Q in shores) <= t}
        A = {i for i in P if rng.random() < .8}
        gain = len(A & B)-matching(H, A, B)+max(len(A & Q) for Q in shores)
        cert = [(K, Q) for K in cliques(H, A & B) if K for Q in shores
                if len(K)+len(A & Q & common(H, P, K)) >
                3+len((A-common(H, P, K))-Q)]
        assert (gain > 3) == bool(cert)
        assert all(len(K) >= 4-t for K, Q in cert)
        n += len(cert)
    assert n
    return n


if __name__ == "__main__":
    print("two-shore witnesses", shores())
    print("traces, strict matching savings, hosts with tips", physical())
    print("sharp passes and failures", sharp())
