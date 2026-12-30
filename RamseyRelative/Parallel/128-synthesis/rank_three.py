"""Exact circulant control for RankThree.md. No third-party dependencies."""
from itertools import combinations


def rank_mod_five(rows):
    pivots = {}
    for row in rows:
        x = {j: 1 for j in row}
        while x:
            i = min(x)
            if i not in pivots:
                inv = pow(x[i], -1, 5)
                pivots[i] = {j: a * inv % 5 for j, a in x.items()}
                break
            factor = x[i]
            for j, a in pivots[i].items():
                y = (x.get(j, 0) - factor * a) % 5
                if y:
                    x[j] = y
                else:
                    x.pop(j, None)
    return len(pivots)


def control():
    v = range(45)
    dist = {4, 7, 8, 9, 13, 16, 19}
    edges = [(a, b) for a, b in combinations(v, 2) if min(b-a, 45-b+a) in dist]
    index = {e: j for j, e in enumerate(edges)}
    rows = [tuple(index[e] for e in combinations(t, 2))
            for t in combinations(v, 3) if all(e in index for e in combinations(t, 2))]
    assert not any(all(e in index for e in combinations(four, 2))
                   for four in combinations(v, 4))
    rank = rank_mod_five(rows)
    assert (len(edges), len(rows), rank) == (315, 405, 315)
    assert all((b-a) % 5 for a, b in edges)
    red = {i for i, (a, b) in enumerate(edges) if (b-a) % 5 in (1, 4)}
    assert all(0 < len(red.intersection(row)) < 3 for row in rows)
    print(len(edges), "edges,", len(rows), "triangles, K4-free, rank mod 5", rank)
    print(len(red), "red and", len(edges)-len(red), "blue, all triangles split")


if __name__ == "__main__":
    control()
