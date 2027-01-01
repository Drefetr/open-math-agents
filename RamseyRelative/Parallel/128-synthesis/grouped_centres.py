"""Finite checks for GroupedCentres. No Ramsey values or order search."""
from itertools import combinations
from math import log2
from random import Random

from centre_savings import alpha
from clearing_triples import edge
from selective_targets import data, safe, sides, subsets


def contacts(parts, E):
    index = {v: i for i, part in enumerate(parts) for v in part}
    return {edge(index[u], index[v]) for u, v in E
            if u in index and v in index and index[u] != index[v]}


def triangles(Q, n):
    # The quotient need not be four-clique-free.
    return [set(t) for t in combinations(range(n), 3) if sides(t) <= Q]


def check(D, groups, a, rng, exact):
    V = set.union(*groups)
    assert sum(map(len, groups)) == len(V)
    adj = {x: set() for x in V}
    for x, y in D:
        adj[x].add(y)
        adj[y].add(x)
    assert all(adj.values())
    Q = contacts(groups, D)
    owner = {x: i for i, group in enumerate(groups) for x in group}
    H = D.copy()
    labels = set()
    for i, G in enumerate(groups):
        N = set.union(*(adj[x] for x in G))
        assert not G & N and safe(N, D) and len(N) <= a
        label = len(V)+i
        labels.add(label)
        H.update(edge(label, x) for x in G | N)
    leaves, bare = set(), set()
    for j, (x, y) in enumerate(sorted(D, key=sorted)):
        z = len(V)+len(groups)+2*j
        H.update([edge(z, x), edge(z, y), edge(z, z+1)])
        leaves.add(z+1)
        bare.add(edge(z, z+1))
    U = V | leaves | {x-1 for x in leaves}
    tri, F = data(U | labels, H)
    T, f = data(U, {e for e in H if e <= U})
    assert f == F == bare and safe(V | leaves, T | f)
    for x, y in D:
        assert {i for i in range(len(groups))
                if {x, y, len(V)+i} in tri} == {owner[x], owner[y]}
    if exact:
        # Tips can always be replaced by leaves.
        c = len(V)+a
        B = {len(V)+i: len(G) for i, G in enumerate(groups)}
        assert max(sum(B.get(x, 1) for x in S) for S in subsets(V | labels)
                   if safe(S, tri)) == c
    TQ = triangles(Q, len(groups))
    for t in TQ:
        used = set()
        for ij in sides(t):
            used.update(next(e for e in D if {owner[x] for x in e} == ij))
        assert 5 <= len(used) <= 6

    for b in range(2, max(map(len, groups))+1):
        parts = []
        for G in groups:
            g = sorted(G)
            rng.shuffle(g)
            parts.extend(g[j:j+b] for j in range(0, len(G)-b+1, b))
        total = 0
        t = 1
        while t <= b:
            chunks = [g[j:j+t] for g in parts for j in range(0, b-t+1, t)]
            n = len(chunks)
            R = contacts(chunks, D)
            total += t*len(R)
            tri_count = len(triangles(R, n))
            assert tri_count <= len(TQ)*max(map(len, groups))**3
            if n <= 13:
                assert t*alpha(set(range(n)), R) <= a
            for p in (.1, .55, 1):
                for d in (2, 5, 10):
                    assert t*(p*n-p**3*tri_count-2*p*p*len(R)/d)*log2(d)/(16*d) <= a
            t *= 2
        assert total <= 2*b*len(parts)*a
    return len(TQ)


def binary(j, rng):
    groups = [set(range(i*j, (i+1)*j)) for i in range(2**j)]
    E = set()
    for x, y in combinations(range(len(groups)), 2):
        bit = j-(x ^ y).bit_length()
        E.add(edge(x*j+bit, y*j+bit))
    assert contacts(groups, E) == sides(range(len(groups)))
    a = j*2**(j-1)
    if j == 2:
        assert alpha(set.union(*groups), E) == a
    print("Bit count, physical vertices, label triangles:",
          j, 2*a, check(E, groups, a, rng, j == 2))


def random_cases(rng):
    # Build graphs maintaining independence of every external neighbourhood.
    count = triangles_seen = 0
    for _ in range(65):
        V = set(range(9))
        groups = [{0, 1, 2}, {3, 4}, {5, 6}, {7, 8}]
        E = set()
        for e in rng.sample(sorted(sides(V), key=sorted), 36):
            F = E | {e}
            if any(e <= G or not safe(set().union(*(f-G for f in F if G & f)), F)
                   for G in groups):
                continue
            E = F
        if set().union(*E) == V:
            triangles_seen += check(E, groups, alpha(V, E), rng, True)
            count += 1
    assert count and triangles_seen
    print("Exact weighted caps and label triangles:", count, triangles_seen)


if __name__ == "__main__":
    rng = Random(151)
    random_cases(rng)
    for j in (2, 3, 4, 5):
        binary(j, rng)
