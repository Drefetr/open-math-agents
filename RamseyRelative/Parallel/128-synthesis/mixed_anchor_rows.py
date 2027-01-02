"""Direct checks on assembled hosts and a compressed check of the family."""
from itertools import combinations, product
from random import Random
from exchange_circuits import subsets
from repeated_opening import links, rank, safe


def check(V, edges, groups, L, F):
    P = set.union(*groups)
    G = links(edges, V)
    r = rank(G, V)
    b = len(groups)
    palette = [(0, 1)] if b == 1 else [(i, (i+1) % 5) for i in range(5)]
    anchors = [0] if b == 1 else [0, 2]
    W = set(range(2 if b == 1 else 5))-set(anchors)
    q = {i: len(V)+i for i in W}
    z = {i: len(V)+5+i for i in L}
    N = {i: {v for v in V if frozenset((v, i)) in G} for i in P}
    R = {}
    D = {}
    out = edges + [(q[i], q[j]) for i, j in palette if i in W and j in W]
    template = []
    for group, a in zip(groups, anchors):
        contacts = {j for j in W if (j, a) in palette or (a, j) in palette}
        template.append(contacts)
        for i in group:
            R[i] = N[i]-set().union(*(N[j] for j in group-{i}))
            D[i] = {j for j in group if N[i] & N[j]} | {i}
            if i in L:
                row = N[i] if i in F else R[i]
                peers = {j for j in group-{i} if not N[j] & row}
                out += [(z[i], j) for j in row | peers | {q[k] for k in contacts}]
    nodes = V | set(q.values()) | set(z.values())
    H = links(out, nodes)
    assert all(bool(H[e]) == bool(G[e]) for e in G)
    assert not any(e <= tips for e in H for tips in H.values())
    direct = rank(H, nodes)
    best = 0
    ok = True
    signs = set()
    clauses = all(not (F & (D[i]-{i})) for i in F)
    for T in subsets(V-P):
        if not safe(T, G):
            continue

        def passes(row):
            inner = [e for e in G if e <= row]
            return not (T & (row-set().union(*inner))) and not any(e <= T for e in inner)

        for J in subsets(W):
            if any(i in J and j in J for i, j in palette):
                continue
            score = len(T)+len(J)
            for group, contacts in zip(groups, template):
                A = {i for i in group if passes(N[i])}
                E = {i for i in group if passes(R[i])}
                if clauses:
                    for x, y in combinations((L-F) & E, 2):
                        blockers = []
                        for u in (x, y):
                            sets = [{v} for v in N[u] & T if not G[frozenset((u, v))]]
                            sets.extend(set(e) for e in G if e <= N[u] & T)
                            blockers.append(sets)
                        if all(blockers) and not set.intersection(*sum(blockers, [])):
                            clauses = False
                if L & (A-E):
                    signs.add(1)
                if L & (E-A):
                    signs.add(-1)
                if b == 1:
                    ok &= len(F & (A-E))-len(F & (E-A)) <= r+1-len(T)-len(L & E)
                local = 0
                for B in subsets(A):
                    full = sum(B <= D[i] for i in F & A)
                    exclusive = sum(B <= {i} for i in (L-F) & E)
                    if b == 1 and len(B) >= 2:
                        ok &= full <= r+1-len(T)-len(B)
                    local = max(local, len(B)+(0 if J & contacts else full+exclusive))
                score += local
            best = max(best, score)
    assert best == direct
    assert not clauses or direct <= r+b
    if b == 1:
        assert ok == (direct <= r+1)
    return signs


def family(h):
    p = 2*h-1
    for f, g in product(range(p+1), repeat=2):
        empty = 2*p+max(0, h-f)+max(0, h-g)
        occupied = max(2*p+1, p+h+max(f, g))
        assert (max(empty, occupied) <= 2*p+1) == (
            h-1 <= min(f, g) and max(f, g) <= h and f+g >= 2*h-1)


if __name__ == "__main__":
    rng = Random(151)
    signs = set()
    count = 0
    for _ in range(80):
        V = set(range(7))
        P = set(range(4))
        edges = [(i, j) for i, j in combinations(V, 2) if j >= 4 and rng.random() < .5]
        G = links(edges, V)
        if any(e <= tips for e in G for tips in G.values()):
            continue
        L = {i for i in P if rng.random() < .85}
        F = {i for i in L if rng.random() < .5}
        for groups in [[P], [{0, 1}, {2, 3}]]:
            signs.update(check(V, edges, groups, L, F))
            count += 1
    assert signs == {-1, 1}
    edges = [(i, j) for i in range(6) for j in range(6, 10) if i//3 == (j-6)//2]
    P = set(range(6))
    for F in [set(), {0, 1, 3, 4}, P]:
        check(set(range(10)), edges, [P], P, F)
    for h in (2, 3, 5, 10, 25):
        family(h)
    print(count, "installations, both signs, assembled and compressed family checks passed.")
