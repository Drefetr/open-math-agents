"""Replay witnesses on the pinned 21 pair input. No search imports."""
import hashlib
import json
import sys
from itertools import combinations
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bits(s):
    while s:
        v = (s & -s).bit_length() - 1
        yield v
        s ^= 1 << v


def mask(labels):
    result = 0
    for v in labels:
        result |= 1 << v
    return result


def union(items):
    result = 0
    for item in items:
        result |= item
    return result


def graph(n, edges):
    g = [0] * n
    for u, v in edges:
        g[u] |= 1 << v
        g[v] |= 1 << u
    return g


def free(g, s):
    return all(not g[v] & s for v in bits(s))


def nbr(g, s):
    return union(g[v] for v in bits(s))


N, C = 160, 50
FULL = (1 << N) - 1
P = FULL ^ 63
SHORES = ((2, 3), (4, 5))
CUT = ((0, 1), (1, 2), (2, 4), (1, 6), (3, 4), (4, 5), (5, 6), (3, 6))
SITE = graph(7, CUT)
MASKS = [s for s in range(128) if free(SITE, s)]
# Ordered by first anchor 2,3,4,5. These are input witnesses, not search hints.
CENTRES = [
    [(14, 35, 87), (19, 38, 157), (7, 26, 68), (7, 10, 114)],
    [(7, 44, 135), (10, 51, 75), (12, 19, 157), (8, 14, 77)],
]
CROSS = {(0, 2): (48, 137, 157), (1, 5): (8, 75, 158)}
WHOLE = [(1, 6, 7), (1, 14, 41)]


def replay(tree, bare, triangles):
    # A pair is forbidden if bare, or if its triangle's third vertex was taken.
    third = [{} for _ in range(N)]
    for tri in triangles:
        for i, j in combinations(tri, 2):
            k = sum(tri) - i - j
            third[i][j] = third[i].get(j, 0) | (1 << k)
            third[j][i] = third[j].get(i, 0) | (1 << k)

    def conflicts(i, used):
        return bare[i] | mask(j for j, other in third[i].items() if other & used)

    def visit(pool, used):
        v = next(stream, -1)
        if v == 255:
            left, best = pool, used.bit_count() + pool.bit_count()
            while left and best > C:
                i = (left & -left).bit_length() - 1
                left ^= 1 << i
                mates = conflicts(i, used) & left
                if mates:
                    left ^= mates & -mates
                    best -= 1
            require(best <= C, "unproved leaf")
            return
        require(0 <= v < N and pool >> v & 1, "invalid split")
        rest = pool ^ (1 << v)
        visit(rest & ~conflicts(v, used), used | (1 << v))
        visit(rest, used)

    stream = iter(tree)
    visit(FULL, 0)
    require(next(stream, None) is None, "unused proof bytes")


def read(seed, tree):
    require(hashlib.sha256(seed).hexdigest() ==
            "617d1196e6110f73af70f1b8337bceee9b1f939ce22319f696296d62e03a6583",
            "need pinned inputs/pair.json")
    d = json.loads(seed)
    require((d["root"], d["cap"], d["n"]) == (0, C, N)
            and d["terminal"] == list(range(N)), "host parameters")
    edges = {tuple(sorted(e)) for e in d["edges"]}
    g = graph(N, edges)
    triangles = {tuple(sorted((u, v, w))) for u, v in edges for w in bits(g[u] & g[v])}
    require(all(free(g, g[u] & g[v]) for u, v in edges), "K4")
    sign = {(min(u, v), max(u, v)): k for u, v, k in d["sign"]}
    marked = {e for tri in triangles for e in combinations(tri, 2)}
    require(len(sign) == len(d["sign"]) and set(sign) == marked, "marking")
    require(all({sign[e] for e in combinations(tri, 2)} == {0, 1}
                for tri in triangles), "monochromatic triangle")
    link = set(range(2, 6))
    require(g[0] == 62 and (0, 1) not in marked, "root")
    require({e for e in edges if set(e) <= link} ==
            {(i, j) for i in SHORES[0] for j in SHORES[1]}, "square")
    require(all({sign[e] for e in marked if i in e and set(e) <= link} == {0, 1}
                for i in link), "alternation")
    replay(tree, graph(N, edges - marked), triangles)
    print("ambient", N, "bare", len(edges - marked), "marked", len(marked),
          "triangles", len(triangles), "upper", C)
    print("tree", len(tree), hashlib.sha256(tree).hexdigest())
    return [graph(N, edges - marked | {e for e in marked if sign[e] == s}) for s in range(2)]


def traces(g):
    # Include/exclude enumeration, with a matching upper bound on each suffix.
    result = {k: [] for k in range(C - 3, C)}

    def extend(pool, chosen):
        size = chosen.bit_count()
        left, best = pool, pool.bit_count() + size
        while left and best >= C - 3:
            i = (left & -left).bit_length() - 1
            left ^= 1 << i
            mates = g[i] & left
            if mates:
                left ^= mates & -mates
                best -= 1
        if best < C - 3 or not pool:
            return
        v = max(bits(pool), key=lambda i: (g[i] & pool).bit_count())
        rest = pool ^ (1 << v)
        take = chosen | (1 << v)
        require(size + 1 < C, "exterior rank")
        if size + 1 >= C - 3:
            result[size + 1].append(take)
        extend(rest & ~g[v], take)
        extend(rest, chosen)

    extend(P, 0)
    return result


def verify(g, deck, a, z, rows, copies=1):
    # Each entry has a first-copy mask in its low N bits. For two copies
    # the other mask is shifted up N bits. Edges lift completely.
    def lift(r):
        return r if copies == 1 else r | (r << N)
    require(rows[0] == lift(a) and rows[2] == lift(z), "anchor change")
    require(all(not r & ~lift(P) and free(g, (r & P) | (r >> N)) for r in rows),
            "illegal row")
    require(all(not rows[i] & rows[j] for i, j in CUT), "edge overlap")
    cap = copies * (C - 1) + 1
    for sites in MASKS:
        blocked = union(rows[i] for i in bits(sites))
        target = cap + 1 - sites.bit_count()
        for k, level in deck.items():
            if copies * k < target:
                continue
            for I in level:
                require((lift(I) & ~blocked).bit_count() < target,
                        ("unpaid", sites, k, I))


def triple(g, deck, a, z, y0, v0, points):
    require(free(g, y0) and free(g, v0) and not y0 & (a | z) and not v0 & z,
            "cover domains")
    require(all(i & (y0 | v0) for i in deck[C - 1]), "cover")
    centres = mask(points)
    require(centres.bit_count() == 3 and not centres &
            (~P | a | z | v0 | nbr(g, y0 | v0)), "inadmissible centres")
    require(all(not ((g[i] | (1 << i)) & (g[j] | (1 << j)))
                for i, j in combinations(points, 2)), "short distance in J")
    q, s, t = points
    rows = [a, y0 | (1 << q) | (1 << s), z, g[q] | (1 << s),
            v0 | (1 << t), g[s] | (1 << q), g[t]]
    verify(g, deck, a, z, rows)
    return rows


def local_checks(g, deck, a, z, d, dp, e):
    top, near = deck[49], deck[48]
    for row in (a, z, d, dp):
        require(free(g, row) and all(row & i for i in top), "old top")
    require(all(i & (a | z) and i & (d | dp) for i in near), "shore")
    for b in (d | e, d | z):
        require(all(i & b for i in top) and all(i & (a | b) for i in near),
                "old B support")
    outside = P & ~(a | z)
    require(all(i & (3 << 157) for i in top) and g[157] >> 158 & 1
            and (3 << 157) & ~outside == 0, "outside edge")
    for v in (157, 158):
        require(any(i & outside == 1 << v for i in top), "outside singleton")
    # Two interchangeable copies. Pay with second copies and replace
    # contested points by first copies, keeping all other memberships.
    q = next(bits(dp & outside))
    def keep(r):
        return r | ((r & ~(d | e)) << N)

    rows = [a | (a << N), keep(dp & outside), z | (z << N), keep(g[q]), d << N,
            (1 << q) | keep(z & ~g[q]), e << N]
    verify(g, deck, a, z, rows, 2)
    return q


def main(seed, tree):
    require(len(MASKS) == 29 and max(map(int.bit_count, MASKS)) == 4 and
            all(free(SITE, m) for m in SITE), "site graph")
    sides = read(seed, tree)
    for s, h in enumerate(sides):
        opp = sides[1 - s]
        g = [r & P if i >= 6 else 0 for i, r in enumerate(h)]
        other = [r & P if i >= 6 else 0 for i, r in enumerate(opp)]
        deck = traces(g)
        require(deck[49] and not h[0] & P, "root plus top")
        require(all(free(h, r) for r in h), "old triangle")
        added = mask(WHOLE[s])
        require(free(h, added), "whole neighbourhood")
        whole = 0
        for bdy in range(64):
            if not free(h, bdy):
                continue
            require(bdy.bit_count() <= 3, "boundary rank")
            for i in deck.get(C - bdy.bit_count(), []):
                if not nbr(h, bdy) & i:
                    whole += 1
                    require((bdy | i) & added, "old maximum missed")
        print("sign", s, "ranks", *(len(deck[k]) for k in (49, 48, 47)),
              "whole", whole, "extension", WHOLE[s])
        for a0 in range(2, 6):
            z0 = a0 ^ 1
            d0 = next(i for i in range(2, 6) if h[z0] >> i & 1)
            a, z, d, dp, e = (h[i] & P for i in (a0, z0, d0, d0 ^ 1, 1))
            pivot = local_checks(g, deck, a, z, d, dp, e)
            points = CENTRES[s][a0 - 2]
            rows = triple(g, deck, a, z, d & ~a, d & a, points)
            yo = opp[z0] & opp[d0] & P & ~(a | z)
            vo = (d & ~a) | (a & d & nbr(other, opp[d0] & P & ~opp[z0]))
            require(free(g, yo) and free(g, vo) and not vo & z and
                    all(i & (yo | vo) for i in deck[49]), "opposite witnesses")
            more = CROSS.get((s, a0))
            if more:
                triple(g, deck, a, z, yo, vo, more)
            print(" x,z", a0, z0, "centres", points, "|T|", rows[6].bit_count(),
                  "cross", more, "double pivot", pivot)
            if (s, a0) == (0, 3):
                left = mask(range(87, 95)) | (1 << 158)
                right = mask(range(95, 103)) | (1 << 157)
                require(all((z | r) in deck[48] and not (z | r) & a and
                            not z & r for r in (left, right)), "near pair")
                require(all(right & ~g[v] == 0 for v in bits(left)), "join")
                # A smaller positive witness from 21, independently replayed.
                verify(g, deck, a, z, [a, 0, z, mask([6, 51]), mask([11, 53, 157]),
                                       mask([6, 28]), 1 << 60])
                print("  two complete projections and singleton repair verified")
    print("eight orders and both whole extensions verified")


if __name__ == "__main__":
    main(*(Path(arg).read_bytes() for arg in sys.argv[1:]))
