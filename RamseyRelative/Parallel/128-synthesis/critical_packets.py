"""Finite local checks for CriticalPackets. No Ramsey order tables."""
from itertools import product
from record_splits import subsets, e, rank, safe, conflicts


def cycle(n):
    return {e(i, (i+1) % n) for i in range(n)}


def leaf(n, u, v, w):
    vertices = set(range(n))
    edges = cycle(n)
    b = n//2
    assert all(safe(a, edges) for a in (u, v, w))
    for a in (u, v):
        assert rank(vertices-a, edges) == b-1
        for i in a:
            assert rank(vertices-(a-{i}), edges) == b
    for f in edges:
        assert rank(vertices, edges-{f}) == b+1
    for banned in (set(), u, v, u | v):
        active = 1+rank(vertices-banned, edges)
        neutral = 1+rank(vertices-banned-w, edges)
        dual = int(n == 15 and banned == u | v)
        assert active == b+int(not banned)-dual
        assert neutral == b-dual
    if n == 15:
        s = {0, 9, 12}
        assert safe(s, edges)
        assert safe({1, 4, 6, 9, 11, 13}, edges)
        assert not w & {1, 4, 6, 9, 11, 13}
        for left in subsets(w):
            before = rank(vertices-left, edges)
            assert before == 7-int(left == w)
            assert rank(vertices-left-s, edges) < before
            assert rank(vertices-left-u-v, edges) < before
    print("cycle and guard identities", n)


def switch():
    # Children 0,1. Path interiors 2,3. Parent 4, twin 5, switches 6,7.
    edges = {e(0, 2), e(2, 3), e(3, 1), e(0, 6), e(1, 7)}
    edges |= {e(i, j) for i, j in product((4, 5), (6, 7))}
    assert conflicts(set(range(8)), edges) == edges
    for flags in subsets({0, 1}):
        legal = [s for s in subsets(set(range(2, 8))) if safe(flags | s, edges)]
        best = max(map(len, legal))
        assert best == 3-int(len(flags) == 2)
        if flags:
            assert all(4 in s for s in legal if len(s) == best)
        else:
            assert any(4 not in s for s in legal if len(s) == best)
    print("binary activation switch ok")


def check_critical(vertices, edges):
    assert conflicts(vertices, edges) == edges
    r = rank(vertices, edges)
    assert all(rank(vertices, edges-{f}) == r+1 for f in edges)
    return r


def roots_and_subdivision(n):
    vertices = set(range(n))
    edges = cycle(n)
    r = check_critical(vertices, edges)
    maxima = [s for s in subsets(vertices) if len(s) == r and safe(s, edges)]
    for top in maxima:
        for root in vertices:
            contacts = {(root-1) % n, (root+1) % n}
            private = contacts-top
            eligible = [s for s in maxima if root not in s and not s & contacts & top]
            assert all(s & private for s in eligible)
            for p in private:
                assert any(s & private == {p} for s in eligible)
    for edge in edges:
        i, j = edge
        new = vertices | {n, n+1}
        changed = (edges-{edge}) | {e(i, n), e(n, n+1), e(n+1, j)}
        assert check_critical(new, changed) == r+1
        # Every deletion away from the path endpoints, including
        # restrictions induced by selecting prescribed exterior labels.
        for d in subsets(vertices-edge):
            assert rank(new-d, changed) == 1+rank(vertices-d, edges)
    print("root witnesses and critical subdivision", n)


if __name__ == "__main__":
    leaf(9, {0, 3, 6}, {1, 4, 7}, {0, 3, 6})
    leaf(15, {0, 3, 6}, {7, 10, 13}, {0, 3, 8})
    switch()
    for size in (5, 7, 9):
        roots_and_subdivision(size)
