"""Rank, directed overlap and low coverage for eight eight-spoke highs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import combinations, permutations

from Order67FourteenHighMaxTenElevenEightSpokes import (
    HighProjection, allowed_geometries, explicit_adjacency, possible_append,
)
from Order67FourteenHighMaxTenNineEightSpokes import chunks, family_case, rank_batch
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighThirteenDegreeNineManyEight import support_rows
from Order67TerminalScreen import vertices


EXPECTED_COUNTS = {
    "shapes": 44010,
    "maximum": 43982,
    "isolates": 43918,
    "leaves": 2717,
    "grade_ten_roots": 10926,
    "refined": 753,
    "labels": 1082561,
    "local": 2482,
}
EXPECTED_LOCAL = {(0, 0): 1321, (0, 1): 32, (1, 0): 91, (1, 1): 2}
EXPECTED_JOINT = (
    ((0, 0, 16, 32, 36, 24), (3, 3, 1, 1, 0, 0), 0, 0, (7, 7, 7, 7, 7, 7)),
    ((0, 0, 24, 36, 36, 24), (3, 3, 0, 0, 0, 0), 1, 0, (7, 7, 7, 7, 7, 7)),
    ((0, 0, 32, 32, 32, 28), (2, 2, 0, 1, 2, 1), 0, 0, (7, 7, 7, 7, 6, 6)),
    ((0, 0, 32, 32, 32, 28), (2, 2, 1, 1, 1, 1), 0, 0, (6, 7, 7, 7, 7, 6)),
    ((0, 0, 32, 32, 32, 28), (2, 2, 1, 1, 1, 1), 0, 0, (7, 6, 7, 7, 7, 6)),
    ((0, 0, 32, 32, 32, 28), (2, 2, 1, 1, 1, 1), 0, 0, (7, 7, 7, 7, 7, 6)),
    ((0, 8, 16, 34, 36, 24), (2, 1, 1, 2, 2, 0), 0, 0, (7, 7, 7, 6, 6, 7)),
    ((0, 16, 32, 32, 34, 28), (2, 2, 1, 2, 0, 1), 0, 0, (7, 6, 7, 6, 7, 6)),
    ((0, 32, 24, 36, 36, 26), (2, 1, 2, 0, 2, 1), 0, 0, (7, 7, 6, 7, 6, 6)),
)
EXPECTED_COVERAGE = (
    (True, 65, {"nodes": 16, "missing_low_pair": 6}),
    (True, 72, {"nodes": 16, "missing_low_pair": 9}),
    (False, 31, {"nodes": 6, "missing_low_pair": 2}),
    (False, 31, {"nodes": 11, "overlap": 2, "missing_low_pair": 8}),
    (False, 31, {"nodes": 11, "overlap": 2, "missing_low_pair": 8}),
    (True, 32, {"nodes": 24, "overlap": 14, "missing_low_pair": 4}),
    (False, 48, {"nodes": 8, "missing_low_pair": 1}),
    (False, 35, {"nodes": 7, "missing_low_pair": 2}),
    (False, 54, {"nodes": 7, "missing_low_pair": 1, "overlap": 1}),
)
EXPECTED_TWELVE = {
    "geometries": 47163,
    "shapes": 2502,
    "maximum": 2502,
    "isolates": 2502,
    "leaves": 2502,
    "grade_ten_roots": 9993,
    "refined": 331,
    "labels": 473625,
    "local": 909,
}
EXPECTED_TWELVE_COVERAGE = (
    *EXPECTED_COVERAGE[2:7],
    (False, 36, {"nodes": 7, "missing_low_pair": 1}),
    EXPECTED_COVERAGE[-1],
)


def full_leaf_twelve_possible(record):
    """Optimistic leaf ranks with the isomorphic leaves counted in groups."""
    graph, attachments, pairs, isolated, degrees = record
    neighbors = tuple(set(vertices(row)) for row in graph)
    lows = tuple(min(7, 10 - degree) for degree in degrees)
    grades = tuple(degree + low for degree, low in zip(degrees, lows, strict=True))
    required = {i for i, count in enumerate(attachments) if count}
    if pairs:
        required.add(-1)
    for selected, width, grade, shortage, excess, mates, paired in support_rows(
        neighbors, attachments, pairs, isolated
    ):
        if width != 7 or grade + sum(grades[i] for i in selected) < 63 + excess:
            continue
        if shortage + sum(8 - lows[i] for i in selected) > 7:
            continue
        required.difference_update(mates)
        if paired:
            required.discard(-1)
        if not required:
            return True
    return False


def rank_batch_twelve(geometries):
    count, rows = rank_batch(
        (record for record in geometries if full_leaf_twelve_possible(record)),
        independence=12,
    )
    count["geometries"] = len(geometries)
    return count, rows


def ordinary_extensions():
    """Graphs on the five low-good grade-nine highs with every edge in a triangle."""
    pairs = tuple(combinations(range(5), 2))
    automorphisms = tuple((i, 1 - i, *p) for i in range(2) for p in permutations((2, 3, 4)))
    seen = set()
    for chosen in range(1 << len(pairs)):
        graph = [0] * 5
        for bit, (i, j) in enumerate(pairs):
            if chosen & 1 << bit:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
        if any(graph[i] & 1 << j and not graph[i] & graph[j] for i, j in pairs):
            continue
        if any(all(graph[i] & 1 << j for i, j in combinations(group, 2))
               for group in combinations(range(5), 4)):
            continue
        seen.add(min(
            tuple(sum(1 << j for j, w in enumerate(p) if graph[v] & 1 << w) for v in p)
            for p in automorphisms
        ))
    return tuple(sorted(seen))


def verify_ordinary_extensions(record):
    graph, attachments, pairs, isolated, label = record
    bare = explicit_adjacency(graph, attachments, pairs) + (0,) * isolated
    lows = label + (8,) * 8
    shape = HighProjection(bare, 12, isolate_count=0, upper_lows=lows)
    if any(possible_append(shape, i, lows) for i in range(14)) or any(
        possible_append(shape, i, lows, high=True) for i in range(5, 14)
    ):
        raise ValueError("Unexpected purity at the eight-mark residue")
    HighProjection.patterns.cache_clear()
    extensions = ordinary_extensions()
    survivors = []
    for extra in extensions:
        ordinary = tuple(bare[i] | neighbors for i, neighbors in enumerate(extra)) + bare[5:]
        accepted, required, _ = overlap_search(
            record, coverage=True, independence=12, ordinary_adj=ordinary
        )
        if accepted:
            survivors.append((extra, required))
    expected = [((0, 0, 0, 0, 0), 62), ((6, 5, 3, 0, 0), 50)]
    if len(extensions) != 24 or survivors != expected:
        raise ValueError(f"Unexpected ordinary high extensions: {len(extensions)}, {survivors}")
    print("ordinary high extensions:", len(extensions), "survivors:", survivors, flush=True)


def verify_joint(pool, local, independence):
    check_family = partial(family_case, independence=independence)
    expected_joint = EXPECTED_JOINT[2:] if independence == 12 else EXPECTED_JOINT
    expected_coverage = EXPECTED_TWELVE_COVERAGE if independence == 12 else EXPECTED_COVERAGE
    joint = tuple(
        row
        for row, (success, _, _) in pool.map(
            check_family, ((row, False) for row in sorted(local)), chunksize=4
        )
        if success
    )
    if joint != expected_joint:
        raise ValueError(f"Unexpected directed overlap projections: {joint}")
    print("after directed overlap:", len(joint), flush=True)
    coverage = tuple(result for _, result in pool.map(
        check_family, ((row, True) for row in joint), chunksize=4
    ))
    if coverage != expected_coverage:
        raise ValueError(f"Unexpected coverage projections: {coverage}")
    print("coverage:", coverage, flush=True)
    if independence == 12:
        (residue,) = (row for row, (accepted, _, _) in zip(joint, coverage, strict=True) if accepted)
        verify_ordinary_extensions(residue)


def replay(workers, independence):
    counts = Counter()
    local = set()
    geometries = allowed_geometries(8)
    if independence == 13:
        geometries = (row for row in geometries if row[2] <= 1)
    rank = rank_batch_twelve if independence == 12 else rank_batch
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, rows in pool.map(rank, chunks(geometries, 48)):
            counts.update(stats)
            local.update(rows)
        if independence == 12:
            if dict(counts) != EXPECTED_TWELVE or len(local) != 548:
                raise ValueError(f"Unexpected rank census: {counts}, {len(local)} typed")
            print("rank census:", dict(counts), "unique typed:", len(local), flush=True)
        else:
            local_by_shape = Counter(row[2:4] for row in local)
            if dict(counts) != EXPECTED_COUNTS or dict(local_by_shape) != EXPECTED_LOCAL:
                raise ValueError(f"Unexpected rank census: {counts}, {local_by_shape}")
            print("rank census:", dict(counts), "unique typed by pair/isolate:", local_by_shape, flush=True)
        verify_joint(pool, local, independence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    args = parser.parse_args()
    replay(args.workers, args.independence)
