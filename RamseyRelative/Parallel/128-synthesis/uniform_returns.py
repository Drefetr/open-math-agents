"""Local tests for UniformReturns. The asymptotic bounds are paper proofs."""
from itertools import combinations
from random import Random

from repeated_opening import links, rank, safe


def subsets(V):
    for i in range(len(V)+1):
        for S in combinations(V, i):
            yield set(S)


def uniform():
    rng = Random(817)
    A, B = set(range(4)), set(range(4, 10))
    tests = wins = 0
    for trial in range(120):
        # A conflict inside the label pool, variable overlapping cross rows.
        edges = [(0, 1), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 4)]
        edges.append((4, 6))
        edges.extend((x, y) for x in A for y in B if rng.random() < .46)
        if trial % 3 == 0:
            edges = [(0, 1), (4, 5), (4, 6), (5, 6), (6, 7), (6, 8), (6, 9),
                     (0, 4), (0, 5), (2, 7), (3, 8), (1, 9)]
        if any(all((i, j) in edges for i, j in combinations(K, 2))
               for K in combinations(sorted(A | B), 4)):
            continue
        G = links(edges, A | B)
        Z = {x: {y for y in B if rng.random() < .65} for x in A}
        H = links(edges, B)
        C = rank(G, A | B)
        family = []
        for T in subsets(B):
            if not safe(T, H):
                continue
            fresh = {x for x in A
                     if any(G.get(frozenset((x, y))) == set() for y in T)
                     or any(e <= T and x in G[e] and tips-Z[x]
                            for e, tips in H.items())}
            family.append((T, fresh))
        for S in subsets(A):
            V = B-set().union(*(Z[x] for x in S))
            J = links(edges, V)
            for T, F in family:
                if T <= V and safe(T, J):
                    for I in subsets(S-F):
                        if not {0, 1} <= I:
                            assert safe(T | I, G)
                            tests += 1
            for j in (1, 2):
                rows = [F for T, F in family if len(T) == C-j+1]
                if rows and all(len(S-F)-int({0, 1} <= S-F) >= j for F in rows):
                    assert rank(J, V) <= C-j
                    wins += 1
    assert tests and wins
    print(tests, "joint returns and", wins, "uniform cap implications passed")


def paid_example():
    # A common list kills support on the unique exterior maximum.
    for k in range(1, 9):
        x, u, v, w = range(4)
        leaves = set(range(4, 4+k))
        E = [(u,v), (x,u), (x,v), (w,u), (w,v)] + [(w,i) for i in leaves]
        B = {u,v,w} | leaves
        G, H = links(E, B | {x}), links(E, B)
        C = rank(G, B | {x})
        assert C == 2+k
        top = [S for S in subsets(B) if len(S) == C and safe(S, H)]
        assert top == [{u,v} | leaves]
        assert H[frozenset((u,v))] == {w}
        assert rank(links(E, B-{w}), B-{w}) == C-1
    print("Eight nonvacuous single-list cap drops passed")


def history():
    # x, y are candidate tips. w is old for x but fresh for y.
    x, y, w, z, h, u, v, a, b = range(9)
    e = frozenset((u, v))
    E = [(u, v), (a, b)] + [(r, s) for r in (x, y, w, z) for s in e]
    E += [(r, s) for r in (h, w, z) for s in (a, b)]
    G = links(E, set(range(9)))
    Z = {x: {w, y}, y: set(), h: set()}
    V = {u, v, a, b, w, z}
    T = {u, v, a, b}
    # Unit test capacity one. First y fills z, h fills w if left free.
    # To force only z in the first tentative fill, make w old for h.
    Z[h] = {w}
    assert safe(T, links(E, V))
    filled = {z}
    assert G[e]-{x}-Z[x] == filled
    assert not (G[frozenset((a, b))]-{h}-Z[h]-filled)
    assert links(E, V)[e]-Z[x] == {z}
    V.remove(z)
    assert safe(T, links(E, V)) and links(E, V)[e] == {w}
    assert not links(E, V)[e]-Z[x]
    # A different label still sees a fresh option on the surviving edge.
    assert links(E, V)[e]-Z[y] == {w}
    assert y in {x} | Z[x] | filled
    # A temporarily filled label must be included in the first-charge bound.
    # On a separate spine both x and y are labels, a third label fills y.
    E2 = [(u, v), (a, b)] + [(r, s) for r in (x, y, z) for s in e]
    E2 += [(r, s) for r in (h, y, w) for s in (a, b)]
    G2 = links(E2, set(range(9)))
    assert G2[e]-{x} == {y, z} and y in G2[frozenset((a, b))]
    # y is absent from x's old list but unavailable as a tip.
    assert y in G2[e]-{x} and not G2[e]-{x}-{y, z}
    print("Surviving-edge and temporary saturation checks passed")


if __name__ == "__main__":
    uniform()
    paid_example()
    history()
