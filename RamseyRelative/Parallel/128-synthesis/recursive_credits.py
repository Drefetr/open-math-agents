"""Small controls for RecursiveCredits. No Ramsey order search."""
from functools import lru_cache
from itertools import product
from random import Random

from contact_tables import add, edge, subs, triangle_free
from heavy_wiring import graph
from return_joins import induced
from mixed_contact_trees import records, row
from exterior_rows import conflicts


def merge_test(d):
    g = graph(1, [])
    blocks = [{add(g), add(g)} for _ in range(2**d)]
    universal = {add(g) for _ in range(3)}
    bits = [[(add(g), add(g)) for _ in range(1 if i == 0 else 3)]
            for i in range(d)]
    for choices in bits:
        for a, b in choices:
            edge(g, a, b)
    for j, B in enumerate(blocks):
        for x in B:
            edge(g, 0, x)
            edge(g, x, add(g))
            for v in universal:
                edge(g, x, v)
            for i, choices in enumerate(bits):
                for pair in choices:
                    edge(g, x, pair[(j >> i) & 1])
    W = set(g)-g[0]-{0}
    out = induced(g, W)
    rows = []

    def install(R, children):
        assert all(not g[v] & R for v in R)
        for B in children:
            assert len((row(g, B) & W)-R) < len(B)
        x = len(g)+len(rows)
        rows.append(R)
        out[x] = set()
        for v in R:
            edge(out, x, v)

    for B in blocks:
        install(row(g, B) & W, [{x} for x in B])
    for i in range(d):
        merged = []
        for L, R in zip(blocks[::2], blocks[1::2]):
            U = L | R
            S = row(g, U) & W
            for choices in bits[:i+1]:
                for j, pair in enumerate(choices):
                    S.discard(pair[j % 2])
            install(S, [L, R])
            merged.append(U)
        blocks = merged
    assert triangle_free(g) and triangle_free(out) and len(out) == len(g)-2
    # Check the strict surplus using every selection on a small actual board.
    tested = 0
    if d == 2:
        for J in subs(range(len(rows)))[1:]:
            left = W-set.union(*(rows[j] for j in J))
            ext = len(left)-sum(x in left and y in left for level in bits for x, y in level)
            base = len(W)-sum(map(len, bits))
            assert ext+len(J) <= base
            tested += 1
    return len(g), len(out), tested


def shared():
    # Shared x is an originally bare neighbour on the first side but
    # nonisolated in the second row. Removing its first obligation can
    # leave the point itself physically present in the combined row.
    g = graph(6, [(0, 3), (1, 3), (2, 3), (2, 4), (3, 4), (1, 5)])
    bans = conflicts(g)
    A, B = {0, 1}, {2}
    assert not records(g, A, bans) and not records(g, B, bans)
    assert records(g, A | B, bans) == {frozenset((3, 4))}
    R = (row(g, A)-{3}) | row(g, B)
    assert 3 in R
    for T in subs({3, 4, 5}):
        if 5 in T or {3, 4} <= T:
            continue
        assert not any(e <= (T-{3}) | A for e in bans)
        assert not any(e <= T | B for e in bans)


def cover_bound(A, B, E):
    for U, V in product(subs(A)[1:], subs(B)[1:]):
        X = set.union(*(A[i] for i in U))
        Y = set.union(*(B[j] for j in V))
        for L in subs(X):
            if len(L) < len(U):
                right = {y for x, y in E if x in X-L and y in Y}
                if len(right) < len(V):
                    return False
    return True


def routing():
    rng = Random(151)
    passed = 0
    for _ in range(120):
        X, Y = set(range(4)), set(range(4, 8))
        A = {i: {x for x in X if rng.random() < .72} for i in range(3)}
        B = {i: {x for x in Y if rng.random() < .72} for i in range(3, 6)}
        E = {(x, y) for x, y in product(X, Y) if rng.random() < .5}
        if not cover_bound(A, B, E):
            continue
        passed += 1
        paths = [(i, x, y, j) for i, j in product(A, B) for x, y in sorted(E)
                 if x in A[i] and y in B[j]]

        def pack(i, used, ports):
            if i == len(A):
                return True
            return any(pack(i+1, used | {j}, ports | {x, y})
                       for k, x, y, j in paths
                       if i == k and j not in used and x not in ports and y not in ports)

        @lru_cache(None)
        def tree(seen, used, tags):
            if len(seen) == len(A)+len(B):
                return True
            for i, x, y, j in paths:
                if (i in seen) == (j in seen) or (x, y) in used:
                    continue
                for z in (x, y):
                    if z not in tags and tree(seen | {i, j}, used | {(x, y)}, tags | {z}):
                        return True
            return False

        assert pack(0, set(), set())
        assert tree(frozenset({0}), frozenset(), frozenset())
    assert 0 < passed < 120
    return passed


if __name__ == "__main__":
    shared()
    print("routing controls passing the two-sided cut", routing())
    print("orders and direct selections", [merge_test(d) for d in (2, 3, 5, 7)])
