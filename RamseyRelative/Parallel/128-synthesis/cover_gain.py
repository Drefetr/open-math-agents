"""Exact small return bills and structural checks of the separation family."""
from itertools import combinations
from random import Random

from repeated_opening import links, safe, rank
from two_tables import subsets


def check(V, edges, A, Y, rng, stats):
    G = links(edges, V)
    if any(e <= L for e in G for L in G.values()):
        return
    W = V-A-Y
    C = rank(G, V)
    d = C-max(len(T) for T in subsets(V) if A <= T and safe(T, G))
    F = []
    for i, j in combinations(A, 2):
        if any(frozenset((i, x)) in G and frozenset((j, x)) in G for x in W):
            continue
        if any((x in e and i in e for x in A-{i, j} for e in F
                if frozenset((j, x)) in F)):
            continue
        F.append(frozenset((i, j)))
    if not F:
        return
    def free(S):
        return not any(e <= S for e in F)

    def blockers(i):
        hits = [e-{i} for e in G if i in e and not G[e] and e-{i} <= W]
        return hits + [e for e in G if i in G[e] and e <= W]
    lists = {i: blockers(i) for i in A}
    available = [R for R in subsets(W) if safe(R, G)]
    for R in rng.sample(available, min(len(available), 5)):
        row_edges = [e for e in G if e <= R]
        isolates = R-set().union(*row_edges)
        def passes(S):
            return not S & isolates and not any(e <= S for e in row_edges)
        X = {rng.choice(sorted(e)) for L in lists.values() for e in L if passes(e)}
        costs = []
        for S in subsets(X):
            if not safe(S, G) or not passes(S):
                continue
            B = {i for i in A if any(e <= S for e in lists[i])}
            cost = len(B)+min(len(Z) for Z in subsets(A-B) if free(A-B-Z))
            assert cost == min(len(Z) for Z in subsets(A) if B <= Z and free(A-Z))
            costs.append(cost-len(S))
        p = min(costs)
        sites = d+p
        if sites < 0:
            continue
        site = max(V)+1
        out = links(edges+[tuple(e) for e in F]+[(site, x) for x in R], (V-Y) | {site})
        assert all(not out[e] for e in F)
        for T in subsets(V-Y):
            if not safe(T | {site}, out):
                continue
            assert safe((T-X) | A, G)
            assert len(T)+sites <= C
            U, S = A-T, X & T
            # For every pivot subset minimise the union of projected points.
            # This is the transversal number of the active intersections.
            for B in subsets(U):
                active = [e & S for i in B for e in lists[i] if e <= T]
                price = min(len(Z) for Z in subsets(S) if all(Z & e for e in active))
                assert len(B)-price <= C-len(T)
            stats["selections"] += 1
        stats["installations"] += 1
        stats["marked rows"] += bool(row_edges)
        stats["gains"] += sites > len(Y)


def family(r):
    h = r*(2+2*r)
    K = h*(h+3)//2+1
    N = []
    def vertex(*adj):
        i = len(N)
        N.append(set(adj))
        for a in adj:
            N[a].add(i)
        return i
    A, X, leaves, F, four, alternatives = set(), set(), set(), [], [], []
    for _ in range(r):
        a, b = vertex(), vertex()
        F.append({a, b})
        A.update([a, b])
        alternatives.extend([vertex(a), vertex(b)])
        for _ in range(r):
            c, d = vertex(), vertex()
            A.update([c, d])
            x, z = vertex(c, d, a), vertex(c, d)
            four.append((a, b, c, d, x, z))
            X.add(x)
            leaves.add(vertex(vertex(x, b)))
    for i, j in combinations(A, 2):
        if {i, j} not in F:
            for _ in range(K):
                leaves.add(vertex(vertex(i, j)))
    R = set().union(*(N[i] for i in A))-X
    def independent(T):
        return all(not N[i] & T for i in T)
    assert independent(R) and independent(A | leaves)
    assert all(not N[i] & N[j] for i in range(len(N)) for j in N[i])
    for i, j in combinations(A, 2):
        common = N[i] & N[j]
        assert not common if {i, j} in F else len(common) >= K
    for a, b, c, d, x, z in four:
        assert N[x] & A == {a, c, d}
        assert len(N[x] & N[b]) == 1
    C = len(leaves)+h
    def witness(S):
        assert len(S) == C and independent(S)
    for shore in (True, False):
        witness(leaves | set(alternatives) |
                {u for _, _, c, d, x, z in four for u in ((c, d) if shore else (x, z))})
    # Perturb the nonpivot shore for a single pendant parent when needed.
    base = set(alternatives) | {u for _, _, _, _, x, z in four for u in (x, z)}
    for leaf in leaves:
        parent, = N[leaf]
        adj = N[parent]-{leaf}
        if adj & X:
            assert len(adj & X) == 1 and len(adj & A) == 1
        else:
            assert not adj & base
    for i, j in F:
        N[i].add(j)
        N[j].add(i)
    sites = {vertex(*R) for _ in range(r)}
    witness(sites | leaves | (A-{row[0] for row in four}))
    assert all(not N[i] & N[j] for i in range(len(N)) for j in N[i])
    print("blocks, order gain, cap", r, len(sites), C)


if __name__ == "__main__":
    rng = Random(151)
    counts = dict.fromkeys(["selections", "installations", "marked rows", "gains"], 0)
    for _ in range(220):
        V = set(range(8))
        A = {0, 1, 2}
        edges = [e for e in combinations(V, 2) if not set(e) <= A and rng.random() < .32]
        check(V, edges, A, {7} if rng.random() < .3 else set(), rng, counts)
    print(counts)
    assert min(counts.values()) > 0
    for r in (1, 2, 3):
        family(r)
