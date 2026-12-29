"""Verify the order input for rank eleven in two independent ways.

Upper-triangular neighbor lists, zero-based. These are the edges decoded
from Kolodyazhny's graph at https://www.ramseygraphs.org/graph/3-12-52-1
(original graph6 order). No software or status from the site is used.
Run with Python 3.10 or newer and assertions enabled.
"""
from collections import Counter
from functools import cache
from itertools import combinations

UPPER = (
    (5, 6, 9, 14, 17, 28, 31, 39, 40, 43, 49),  # 0
    (6, 7, 9, 14, 16, 17, 20, 29, 34, 45, 51),  # 1
    (9, 22, 26, 28, 30, 34, 38, 39, 40, 44, 50),  # 2
    (6, 7, 12, 14, 21, 23, 25, 34, 41, 50),  # 3
    (9, 12, 16, 26, 28, 29, 33, 34, 36, 44, 45),  # 4
    (18, 19, 21, 26, 32, 34, 35, 38, 41, 44),  # 5
    (15, 18, 19, 24, 26, 38, 44, 46),  # 6
    (15, 26, 28, 31, 39, 46, 48, 49),  # 7
    (11, 12, 15, 16, 17, 19, 22, 31, 32, 37, 47),  # 8
    (11, 13, 21, 32, 35, 41, 42),  # 9
    (11, 12, 14, 16, 19, 21, 25, 31, 36, 46, 50),  # 10
    (18, 23, 26, 34, 39, 44, 45, 49),  # 11
    (20, 27, 30, 35, 39, 43, 48),  # 12
    (16, 20, 25, 26, 29, 34, 43, 45, 47, 48),  # 13
    (22, 26, 32, 33, 37, 47, 48),  # 14
    (27, 30, 33, 34, 35, 36, 41, 43),  # 15
    (18, 23, 40, 41, 42, 49),  # 16
    (21, 23, 25, 26, 36, 46, 48, 50),  # 17
    (22, 28, 30, 31, 48, 50, 51),  # 18
    (23, 28, 29, 42, 48, 51),  # 19
    (28, 31, 33, 36, 40, 41, 44, 49),  # 20
    (22, 24, 33, 40, 43, 47),  # 21
    (25, 27, 36, 45, 46, 49),  # 22
    (27, 30, 31, 33, 35, 43),  # 23
    (28, 31, 32, 34, 35, 39, 41, 48, 49),  # 24
    (28, 30, 33, 35, 44, 51),  # 25
    (42, 51),  # 26
    (28, 29, 32, 38, 42, 47, 50),  # 27
    (37,),  # 28
    (31, 37, 39, 40, 41, 49),  # 29
    (32, 37, 45, 47, 49),  # 30
    (38, 42),  # 31
    (36, 40, 43, 46),  # 32
    (38, 39, 46, 50),  # 33
    (42, 46),  # 34
    (37, 40, 50),  # 35
    (37, 39, 47),  # 36
    (38, 42, 43, 46),  # 37
    (45, 48, 49, 51),  # 38
    (42, 51),  # 39
    (45, 48, 51),  # 40
    (45, 46, 51),  # 41
    (44, 45),  # 42
    (44, 50, 51),  # 43
    (47, 48),  # 44
    (50,),  # 45
    (47,),  # 46
    (51,),  # 47
    (),  # 48
    (50,),  # 49
    (),  # 50
    (),  # 51
)


def count_by_size():
    """Independence polynomial by deletion / closed-neighborhood deletion."""
    n = len(UPPER)
    adj = [0] * n
    for i, row in enumerate(UPPER):
        assert list(row) == sorted(set(row)) and all(i < j < n for j in row)
        for j in row:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    assert sum(v.bit_count() for v in adj) == 566
    for i, row in enumerate(UPPER):
        for j in row:
            assert not adj[i] & adj[j]

    @cache
    def poly(s):
        if not s:
            return (1,)
        v = s.bit_length() - 1
        rest = s ^ (1 << v)
        a = list(poly(rest))
        b = poly(rest & ~adj[v])
        if len(b) == len(a):
            a.append(0)
        for i, t in enumerate(b):
            a[i + 1] += t
        return tuple(a)

    counts = poly((1 << n) - 1)
    poly.cache_clear()
    return counts


def count_maximal():
    """Maximal cliques of the complement by pivoted Bron-Kerbosch on sets."""
    vertices = set(range(len(UPPER)))
    edges = {(i, j) for i, row in enumerate(UPPER) for j in row}
    assert all((i, j) not in edges or (j, k) not in edges or (i, k) not in edges
               for i, j, k in combinations(range(len(UPPER)), 3))
    link = {i: {j for j in vertices - {i}
                if (min(i, j), max(i, j)) not in edges} for i in vertices}
    counts = Counter()

    def extend(size, available, excluded):
        if not available and not excluded:
            counts[size] += 1
            return
        pivot = max(available | excluded, key=lambda v: len(link[v] & available))
        for i in available - link[pivot]:
            extend(size + 1, available & link[i], excluded & link[i])
            available.remove(i)
            excluded.add(i)

    extend(0, vertices, set())
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(UPPER) == 52
    c = count_by_size()
    m = count_maximal()
    print("all independent sets from size zero", c)
    print("maximal independent sets", sorted(m.items()))
    assert len(c) - 1 == max(m) == 11
    assert c[11] == m[11] > 0
    print("order 52, 283 edges, triangle-free, independence number 11")
