"""Finite row installations, exact weighted draws, and simultaneous exchanges."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from repeated_opening import links, safe, rank
from spanning_rows import adj
from two_tables import subsets


def law(packets, indices, N, tests, totals):
    # One packet per blocker, allowing different packets to share an endpoint.
    available = {i for i, (v, _) in enumerate(packets) if v in indices}
    J = {i: {j for j in available if packets[j][0] != packets[i][0]
             and any(N[x] & packets[j][1] for x in packets[i][1])} for i in available}
    a = {i: Q(i+2, i+1) for i in available}
    q = {i: a[i]/(a[i]+prod(1+a[j] for j in J[i])) for i in available}
    samples = [(B, prod((a[i] for i in B), start=Q(1))) for B in subsets(available)
               if not any(J[i] & B for i in B)]
    Z = sum(w for _, w in samples)
    for D in tests:
        D = available & D
        miss = sum(w for B, w in samples if not D & B) / Z
        assert miss <= prod(1-q[i] for i in D)
        totals["ratios"] += 1
    return samples, q


def check(V, edges, A, totals):
    H = links(edges, V)
    N = adj(V, H)
    assert not any(N[x] & A for x in A)
    C = rank(H, V)
    tops = [set(B) for B in combinations(V, C) if safe(set(B), H)]
    packets = [(x, {y}) for x in A for y in N[x] if not H[frozenset((x, y))]]
    packets += [(x, set(e)) for x in A for e in H if x in H[e]]
    budget = sum(len({y for e in H if x in H[e] for y in e}) for x in A)
    if len(packets) > 10:
        return
    z = max(V)+1

    def install(R):
        assert safe(R, H)
        out = links(edges+[(x, z) for x in R], V | {z})
        assert all(out[e] == H[e] or H[e] for e in H)
        assert sum(1 for e in out if z in e and out[e]) <= budget
        totals["rows"] += 1
        return [T for T in tops if safe(T | {z}, out)]

    pool = set().union(*(N[x] for x in A))
    shared = {y for y in pool if len(N[y] & A) > 1}
    for S in subsets(A):
        U = set().union(*(N[x] for x in S))
        overlap = U & set().union(*(N[x] for x in A-S))
        d = C-max(len(B) for B in subsets(V) if S <= B and safe(B, H))
        for T in tops:
            if not T & (A-S):
                assert len(T & (U-overlap)) >= len(S-T)+d-len(T & overlap)
                totals["overlap"] += bool(overlap)
    paid = 0
    for D in subsets(pool):
        if not shared <= D or any(len(N[x] & D) > 1 for x in A):
            continue
        if any(not e & D and e <= pool and len(set().union(*(N[y] & A for y in e))) > 1
               for e in H):
            continue
        for S in subsets(A):
            row = (A-S) | (set().union(*(N[x] for x in S))-D)
            hits = install(row)
            paid += not hits
            for T in hits:
                assert not T & (A-S)
                for B in subsets(S-T):
                    omit = set().union(*(N[x] & D for x in B))
                    assert omit <= T and len(omit) == len(B)
                    assert safe((T-omit) | B, H)
                    totals["exchanges"] += bool(B)
        totals["certificates"] += 1
    if shared:
        return
    records = {(frozenset(T & A), frozenset(i for i, (_, e) in enumerate(packets)
                                            if e <= T)) for T in tops}
    _, q = law(packets, A, N, [D for _, D in records], totals)
    eta = {x: min([q[i] for i, (y, _) in enumerate(packets) if x == y] or [Q(1)])
           for x in A}
    accumulated = Q(0)
    for S in subsets(A):
        cost = sum(prod(1-eta[i] for i in S-I) for I, _ in records if I <= S)
        accumulated += cost*prod(eta[i] for i in A-S)
        samples, _ = law(packets, S, N, [D for _, D in records], totals)
        wins = 0
        for B, _ in samples:
            row = (A-S) | set().union(*(packets[i][1] for i in B))
            hits = install(row)
            for T in hits:
                assert not T & (A-S) and not any(packets[i][1] <= T for i in B)
            wins += not hits
        assert cost >= 1 or wins
        paid += wins
    assert accumulated == len(records)
    assert paid or len(records) >= prod(1+eta[i] for i in A)
    totals["paid"] += bool(paid)
    totals["resistant to draws"] += not paid


if __name__ == "__main__":
    rng = Random(151)
    stats = dict.fromkeys(["ratios", "rows", "overlap", "exchanges", "certificates",
                           "paid", "resistant to draws"], 0)
    check(set(range(8)), [(x, x+4) for x in range(4)], set(range(4)), stats)
    for _ in range(100):
        V = set(range(7))
        A = {0, 1, 2}
        edges = [e for e in combinations(V, 2) if not set(e) <= A and rng.random() < .28]
        H = links(edges, V)
        if not any(e <= L for e in H for L in H.values()):
            check(V, edges, A, stats)
    print(stats)
    assert min(stats.values()) > 0
