"""Checks of EdgeFans on physical graphs. No Ramsey search."""
from collections import Counter
from itertools import product
from random import Random
from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from return_joins import induced


def erase(g, u, v):
    h = induced(g, set(g))
    assert h[u] & h[v]
    h[u].remove(v)
    h[v].remove(u)
    return h


def install(h, contacts):
    out = induced(h, set(h))
    for a, b in contacts:
        edge(out, a, b)
    assert all(not out[a] & out[b] for a, b in contacts)
    return out


def fans(stats):
    rng = Random(978)
    A, B = set(range(2, 6)), set(range(6, 9))
    for _ in range(18):
        g = graph(10, [(0, 1), (2, 3), (3, 4), (4, 5), (5, 2),
                       (9, 2), (9, 3), (9, 5)])
        for a in A:
            edge(g, 0, a)
        for b in B:
            edge(g, 1, b)
        for a, b in [(6, 7), (7, 8)] + list(product(A | {9}, B)):
            if rng.randrange(3) == 0 and all(not g[t] & g[a] & g[b]
                                              for t in g[a] & g[b]):
                edge(g, a, b)
        old = conflicts(g)
        h = erase(g, 0, 2)
        bans = conflicts(h)
        W = [s for s in subs(g) if safe(s, bans) and not safe(s, old)]
        assert W and all({0, 2} <= s and 1 not in s and {3, 5} & s for s in W)
        D = {a: {b for b in B if g[a] & g[b]} for a in A}
        rows = [s for s in subs(B) if all(not g[x] & s for x in s)]
        for I, L, R in product(rows, repeat=3):
            if I & (L | R):
                continue
            targets = {2: I, 3: L, 5: R}
            contacts = [(a, b) for a, row in targets.items() for b in row-D[a]]
            new = conflicts(install(h, contacts))
            actual = [s for s in W if safe(s, new)]
            expected = [s for s in W if all(s & row <= D[a]
                                             for a, row in targets.items() if a in s)]
            assert actual == expected
            stats['fan tests'] += 1
            stats['partial survival'] += 0 < len(actual) < len(W)


def rank(g):
    bans = conflicts(g)
    return max(len(s) for s in subs(g) if safe(s, bans))


def distant(stats):
    # H has a length-five path 0-4-10-11-7-1. Each link has a
    # two-edge path and an isolate. The middle vertices double as tips.
    A, B = set(range(2, 6)), set(range(6, 10))
    H = graph(12, [(2, 3), (3, 4), (6, 7), (7, 8), (10, 11)])
    for side, u, tip in [(A, 0, 10), (B, 1, 11)]:
        for x in side:
            edge(H, u, x)
            edge(H, tip, x)
    for b in (1, 6, 7, 9):
        g = induced(H, set(H))
        edge(g, 0, b)
        assert not g[0] & g[b]
        c = rank(g)
        if b == 1:
            tests = [(0, 2, [(2, 6), (2, 8), (2, 9), (3, 7)])]
        else:
            I = {7} if b == 7 else {6, 8, 9}
            J = B-I
            if b != 9:
                I.discard(9)
                J.add(9)
            tests = [(0, 2, [(2, 1)] + [(0, i) for i in I-{b}] + [(3, j) for j in J])]
            y = 6 if b == 9 else b
            targets = [(1, 2), (1, 4), (1, 5)] + [(z, 3) for z in g[1] & g[y]]
            if b == 9:
                targets.append((y, 0))
            tests.append((1, y, targets))
        for u, v, contacts in tests:
            h = erase(g, u, v)
            out = install(h, contacts)
            assert rank(out) <= c
            stats['distance tests'] += 1
            stats['erasure increased cap'] += rank(h) > c


def essential():
    # The vetoes really remove an excess on this distance-five control.
    g = graph(13, [(0, 1), (0, 2), (0, 3), (0, 4), (2, 3), (3, 4),
                   (2, 5), (3, 5), (4, 6), (1, 7), (7, 8), (8, 9),
                   (9, 1), (1, 8), (5, 10), (5, 11), (11, 7), (11, 8), (1, 12)])
    h = erase(g, 0, 2)
    out = install(h, [(2, 7), (2, 9), (3, 8), (2, 12)])
    caps = tuple(map(rank, (g, h, out)))
    print('essential control', caps)
    assert caps == (8, 9, 8)


if __name__ == '__main__':
    essential()
    counts = Counter()
    fans(counts)
    distant(counts)
    print(dict(counts))
