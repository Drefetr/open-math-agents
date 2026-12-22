"""Replay the profiles and catalogue statistic for the improved ten-anchor bound."""

import argparse
from collections import Counter
import gzip
from itertools import combinations_with_replacement, product
from pathlib import Path

from Order67FourHighCheck import private_group_cost, residual_edge_floor
from Order67PackingCheck import RAMSEY, graph6_neighbors
from Order67ThreeHighCheck import check_hash


LINK_CAP = ((13, 9, 7), (8, 6, 4), (5, 3, 2), (2, 1), (0,))
CATALOGUES = {
    9: ("r44_9.g6", 14701, 9, "fcdcf01e586bf1d34860e4bd6d8f8d4ad91a02baa9acfea73ab7593f7c214287"),
    10: ("r44_10.g6.gz", 103706, 14, "c34980e1ce734573d3a92486c6071144e154ee53e049b0e050cb1f8ffe0f6691"),
    11: ("r44_11.g6.gz", 546356, 19, "05eec90c5c14659e31f5e2c31a810b75649ba7d670d01a079ed9aabf17a3bbbc"),
    12: ("r44_12.g6.gz", 1449166, 26, "4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f"),
    13: ("r44_13.g6.gz", 1184231, 33, "a76a78c94ae8e5bdba295516425da34f0efd9fd323ec1bb697e01a744c577467"),
    14: ("r44_14.g6.gz", 130816, 41, "80dfbe37ddfe1f0adea6e38f19124ecbfc0ddb277b0126389c4a3cc480f08b47"),
    15: ("r44_15.g6", 640, 50, "53a46ba21cb16805eb07775b60746f783864388538368955e72cbdae5ae8f4e1"),
}
EXPECTED = {
    (9, 9, (1, 0, 1, 0, 8)),
    (10, 14, (0, 0, 4, 0, 6)),
    (10, 15, (0, 0, 4, 0, 6)),
    (11, 19, (0, 0, 3, 4, 3)),
    (11, 19, (0, 0, 2, 6, 2)),
    (12, 26, (0, 1, 0, 9, 0)),
    (12, 26, (0, 0, 2, 8, 0)),
}


def cost(z, p, q):
    base = private_group_cost(z, p)
    if not q:
        return base
    needed = 5 - p
    untouched = needed + RAMSEY[needed - 1] - 1
    if needed == 3 and q == 2:
        untouched = 5
    return max(base, z - untouched)


def profiles(density):
    for z in range(18):
        covered = 57 - z
        floor = max(residual_edge_floor(z), density.get(z, 0))
        for sizes in combinations_with_replacement(range(5), 10):
            private = sum(sizes)
            if private > covered or 2 * covered - private != 62:
                continue
            counts = Counter(sizes)
            options = []
            for p, cap in enumerate(LINK_CAP):
                # Equal-size anchors are interchangeable in the numerical screen.
                # Keep totals of unique vertices, link capacity, and cross cost.
                options.append({(sum(qs), sum(cap[q] for q in qs), sum(cost(z, p, q) for q in qs))
                                for qs in combinations_with_replacement(range(len(cap)), counts[p])})
            ceiling = None
            for choice in product(*options):
                uniques, links, cross = map(sum, zip(*choice))
                ordinary_min = max(z, 2 * z - uniques)
                if ordinary_min > links:
                    continue
                bound = (13 * z - ordinary_min - cross) // 2
                ceiling = bound if ceiling is None else max(ceiling, bound)
            if ceiling is not None:
                for e in range(floor, ceiling + 1):
                    yield z, e, tuple(counts[p] for p in range(5))


def check_catalogue(directory, size):
    name, row_count, edge_floor, digest = CATALOGUES[size]
    path = directory / name
    check_hash(path, digest)
    count = 0
    minimum_edges = size * (size - 1) // 2
    eligible = Counter()
    opener = gzip.open if path.suffix == ".gz" else open
    encoded_size = 1 + ((size * (size - 1) // 2) + 5) // 6
    with opener(path, "rb") as stream:
        for row in stream:
            row = row.rstrip(b"\r\n")
            assert len(row) == encoded_size and row[0] == 63 + size
            edges = sum((byte - 63).bit_count() for byte in row[1:])
            minimum_edges = min(minimum_edges, edges)
            count += 1
            if size == 12 and edges == 26:
                adj = graph6_neighbors(row, size, edges)
                endpoints = sum(any(neighbors & (1 << v) and not neighbors & other
                                    for v, other in enumerate(adj)) for neighbors in adj)
                eligible[endpoints] += 1
    assert count == row_count and minimum_edges == edge_floor
    if size == 12:
        assert eligible == {0: 2, 2: 4, 3: 1, 4: 1}
        print("Order-12 extremal graphs by internally bare endpoint count:", sorted(eligible.items()))
    return minimum_edges


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogues", type=Path, help="directory with the pinned order 9 through 15 catalogues")
    args = parser.parse_args()
    density = {size: check_catalogue(args.catalogues, size) for size in CATALOGUES}
    rows = set(profiles(density))
    assert rows == EXPECTED, sorted(rows)
    print("Effective-62 profiles:", sorted(rows))
    print("The written proof excludes all seven profiles.")


if __name__ == "__main__":
    main()
