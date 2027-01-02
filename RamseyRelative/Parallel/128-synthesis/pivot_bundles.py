"""Small independent tests for PivotBundles. No Ramsey-order search."""
from itertools import combinations
from random import Random

from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced, colour

L = {0, 2, 9, 11}
shores = [{1, 3, 5, 7}, {4, 6, 8, 10}]
sites = set.union(*shores)
Q = graph(12, [(i, j) for i, j in combinations(range(12), 2)
               if (i-j) % 13 in {1, 5, 8, 12}])


def independent(g, S):
    return all(not g[x] & S for x in S)


def safe(bans, S):
    return not any(e <= S for e in bans)


def template():
    for n, parts in [(5, [{0, 2}, {1, 3}, {4}]),
                     (8, [{0, 2, 5}, {1, 3, 6}, {4, 7}])]:
        steps = {1, n-1} if n == 5 else {1, 4, 7}
        H = graph(n, [(i, j) for i, j in combinations(range(n), 2)
                      if (i-j) % n in steps])
        assert triangle_free(H) and all(independent(H, s) for s in parts)
        assert max(len(s) for s in subs(H) if independent(H, s)) == len(parts[0])
    assert triangle_free(Q)
    assert all(independent(Q, s) for s in [L, *shores])
    assert max(len(s) for s in subs(Q) if independent(Q, s)) == 4
    for J in subs(sites):
        if independent(Q, J):
            assert len(set().union(*(Q[s] & L for s in J))) >= len(J)


def example(p, count, leaves):
    g = graph(p, [])
    cycles, tips = [], []
    for _ in range(count):
        C = [add(g) for _ in range(5)]
        cycles.append(C)
        tips.append([])
        for x, y in zip(C, C[1:]+C[:1]):
            edge(g, x, y)
            for u in range(p):
                edge(g, u, x)
            z = add(g)
            tips[-1].append(z)
            edge(g, x, z)
            edge(g, y, z)
    bundles = {u: {add(g) for _ in range(leaves)} for u in range(p)}
    for u, B in bundles.items():
        for v in B:
            edge(g, u, v)
    return g, cycles, tips, bundles


def physical():
    g, cycles, tips, B = example(4, 1, 1)
    original = conflicts(g)
    C = cycles[0]
    K = set(g)-set(B)-{C[0]}
    h = induced(g, K)
    name = {s: len(g)+s for s in sites}
    h.update({v: set() for v in name.values()})
    owner = dict(zip(sorted(L), sorted(B)))
    for i, side in enumerate(shores):
        for s in side:
            row = set(C[1+i::2])
            for x in Q[s] & L:
                row.update(B[owner[x]])
            for v in row:
                edge(h, name[s], v)
            for t in Q[s] & sites:
                edge(h, name[s], name[t])
    assert len(h)-len(g) == 3
    output = conflicts(h)
    assert all(len(e) == 2 for e in output if not e <= K)
    traces = [T for T in subs(K) if safe(output, T)]
    total = 0
    for J in subs(sites):
        if not independent(Q, J):
            continue
        blocked = set().union(*(h[name[s]] for s in J))
        returned = {owner[x] for s in J for x in Q[s] & L}
        for T in traces:
            if T & blocked:
                continue
            assert safe(original, T | returned)
            assert len(T | returned) >= len(T)+len(J)
            total += 1
    print("physical selections decoded", total)


def deletion():
    g, cycles, tips, _ = example(8, 3, 3)
    W = set().union(*cycles, *tips)

    def works(Y):
        h = induced(g, W-set(Y))
        live = [x for C in cycles for x in C if x in h
                and any(h[x] & h[y] for y in set(C) & h[x])]
        # No extra edges among surviving live endpoints need to be ignored.
        return all(colour(h, set(live) & set(C), 2) is not None for C in cycles)

    assert all(not works(Y) for j in range(3) for Y in combinations(W, j))
    assert works([C[0] for C in cycles])


def extraction():
    rng = Random(42)
    for _ in range(80):
        F = graph(10, [e for e in combinations(range(10), 2) if rng.random() < .24])
        groups = [s for s in subs(F) if len(s) == 4 and independent(F, s)]
        z = max(len(U) for U in subs(F) if not any(s <= U for s in groups))
        left = set(F)
        for s in groups:
            if s <= left:
                left -= s
        assert len(left) <= z <= 3*(1+max(map(len, F.values())))


if __name__ == "__main__":
    template()
    physical()
    deletion()
    extraction()
    print("template, shared deletion and quartet extraction passed")
