"""Check the supported odd-path criterion of Guard.md on small links."""
from collections import Counter
from itertools import combinations, product

from check import edge, independent, members, subsets
from witnesses import mask

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def neighbours(rows, labels):
    result = 0
    for i in members(labels):
        result |= rows[i]
    return result


def closure(L, M, forced):
    X = forced
    while True:
        Y = neighbours(L, X)
        if X & Y:
            return None
        more = neighbours(M, Y) & ~X
        if not more:
            return ((1 << len(L))-1) ^ Y
        X |= more


def path(L, M, forced):
    # Enumerate simple paths separately. Even steps must be supported.
    def walk(v, used, length):
        if length % 2 and mask(v) & forced:
            return length
        row = (M if length % 2 else L)[v]
        return min((walk(j, used | mask(j), length+1)
                    for j in members(row & ~used)), default=100)

    return min((walk(v, mask(v), 0) for v in members(forced)), default=100)


def restores(L, M, forced, contacts):
    # Test every singleton and every link pair by actual status in the
    # one-site graph. An old link edge gains support if both ends are copied.
    if forced & ~contacts:
        return False
    bare = sum(mask(i) for i in members(contacts) if not L[i] & contacts)
    if forced & ~bare:
        return False
    for i, j in combinations(range(len(L)), 2):
        if not (L[i] & mask(j)):
            continue
        if bare & mask(i, j) or mask(i, j) & ~contacts == 0:
            continue
        if M[i] & mask(j):
            return False
    return True


def run():
    counts = Counter()
    n = 6
    # Fixed independent forced set F. Enumerate every possible pair of
    # sizes of its intersections with the shores, up to relabelling.
    for i, j in product(range(4), repeat=2):
        F = mask(*range(i), *range(3, 3+j))
        pairs = [(s, t) for s in range(3) for t in range(3, 6)
                 if s >= i or t >= 3+j]
        for code in product(range(3), repeat=len(pairs)):
            L, M = [0]*n, [0]*n
            for (s, t), c in zip(pairs, code):
                if c:
                    edge(L, s, t)
                if c == 2:
                    edge(M, s, t)
            assert independent(L, F)
            U = closure(L, M, F)
            length = path(L, M, F)
            possible = any(restores(L, M, F, row) for row in subsets(63))
            assert possible == (length == 100) == (U is not None)
            if possible:
                assert restores(L, M, F, U)
            counts[length] += 1
    print("Bipartite link controls", sum(counts.values()), "feasible", counts[100],
          "blocked at length 3", counts[3], "length 5", counts[5])


if __name__ == "__main__":
    run()
