"""Exact checks of the mask law, physical projections and paid rank drop."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from repeated_opening import links, rank, safe
from two_tables import subsets


def masks():
    # Old matching plus an isolate gives both kinds of restrictions.
    W = set(range(5))
    old = [(0, 1), (2, 3)]
    H = links(old, W)
    E = {frozenset(e) for e in combinations(W, 2)} - H.keys()
    p = {e: Q(1+sum(e) % 3, 5) for e in E}
    z = {}
    for e in E:
        D = {f for f in E if e ^ f in H}
        B = [(f, g) for f, g in combinations(E-{e}, 2) if f ^ g == e]
        z[e] = p[e]*prod(1-p[f] for f in D)*prod(1-p[f]*p[g] for f, g in B)
    law = {}
    for F in subsets(E):
        out = links(old+[tuple(e) for e in F], W)
        if any(out.values()):
            continue
        law[frozenset(F)] = prod(p[e] if e in F else 1-p[e] for e in E)
    total = sum(law.values())
    for absent in subsets(E):
        live = {F: w for F, w in law.items() if not F & absent}
        mass = sum(live.values())
        assert mass <= total*prod(1-z[e] for e in absent)
        for e in E-absent:
            assert sum(w for F, w in live.items() if e in F) >= z[e]*mass
    print("mask law", len(law), "permitted sets,", 2**len(E), "absence sets")


def projections():
    rng = Random(151)
    V = set(range(8))
    checks = 0
    kinds = set()
    for _ in range(120):
        edges = [e for e in combinations(V, 2) if rng.random() < .34]
        G = links(edges, V)
        if any(e <= L for e in G for L in G.values()):
            continue
        C = rank(G, V)
        P = set(rng.sample(sorted(V), 3))
        if not safe(P, G):
            continue
        H = links(edges, V-P)
        forbidden = {e for e in G if not G[e]} | {
            e | {v} for e in G for v in G[e]}
        for T in subsets(V-P):
            q = len(T)+len(P)-C
            if q <= 0 or not safe(T, H):
                continue
            lists = []
            for e in forbidden:
                if e <= P | T:
                    assert e & P and e & T
                    kinds.add((len(e & P), len(e & T)))
                    lists.append(list(product(e & P, e & T)))
            for projected in product(*lists):
                assert any(len({x for x, y in M}) == len({y for x, y in M}) == q
                           for M in combinations(projected, q))
                checks += 1
    assert kinds == {(1, 1), (2, 1), (1, 2)}
    print("matching checks", checks)


def control(m, K):
    U = set(range(2*m))
    edges = [(i, i+m) for i in range(m)]
    bank = {i: set() for i in U}
    aimed = {}
    t = 2*m
    for i, j in combinations(U, 2):
        for _ in range(K):
            a, b = t, t+1
            t += 2
            bank[i].add(a)
            bank[j].add(b)
            aimed[a], aimed[b] = j, i
            edges.extend([(i, a), (a, b), (b, j)])

    def tree(options):
        nonlocal t
        if len(options) == 1:
            return []
        h = len(options)//2
        L, R = options[:h], options[h:]
        a, b = t, t+1
        t += 2
        edges.append((a, b))
        edges.extend((a, x) for x in L)
        edges.extend((b, x) for x in R)
        return [(a, b)]+tree(L)+tree(R)

    switches = {i: tree(sorted(bank[i])) for i in U}
    V = set(range(t))
    G = links(edges, V)
    H = links(edges, V-U)
    assert not any(G.values()) and not any(H.values())
    for i, j in combinations(U, 2):
        close = [(a, b) for a in bank[i] for b in bank[j]
                 if frozenset((a, b)) in H]
        assert len(close) == len(set(sum(close, ())))//2 == K
    full = edges+[(a, b) for i in range(m) for a in bank[i] for b in bank[i+m]]
    out = links(full, V-U)
    assert not any(out.values())
    s = (2*m-1)*K
    for i in U:
        for chosen in subsets(bank[i]):
            free = sum(any(all(frozenset((v, u)) not in H for u in chosen)
                           for v in e) for e in switches[i])
            assert free+len(chosen) == s-1+bool(chosen)
    C = 2*m*s
    for state in product([0, 1], repeat=m):
        selected = {i+z*m for i, z in enumerate(state)}
        T = set(selected)
        for i in U:
            if i not in selected:
                T.add(next(v for v in bank[i] if aimed[v] == (i+1)%(2*m)))
            for e in switches[i]:
                T.add(next(v for v in e if all(frozenset((u, v)) not in G for u in T)))
        assert len(T) == C and safe(T, G)
        assert len(T-selected) == C-m and safe(T-selected, out)
    # Optimize exactly over active banks. A partial state using several
    # options never beats keeping one of them and optimizing its switches.
    for graph, expected in [(H, C), (out, C-m)]:
        def feasible(indices, taken):
            if not indices:
                return True
            i, *rest = indices
            return any(feasible(rest, taken | {v}) for v in bank[i]
                       if all(frozenset((u, v)) not in graph for u in taken))
        best = max(len(I) for I in subsets(U) if feasible(sorted(I), set()))
        assert 2*m*(s-1)+best == expected
    print("physical control", m, K, "rank", C, "to", C-m)


if __name__ == "__main__":
    masks()
    projections()
    control(2, 4)
    control(3, 2)
