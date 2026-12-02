"""Rank, directed overlap and low coverage for eight eight-spoke highs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from Order67FourteenHighMaxTenElevenEightSpokes import allowed_geometries
from Order67FourteenHighMaxTenNineEightSpokes import chunks, family_case, rank_batch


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


def verify_joint(pool, local):
    joint = tuple(
        row
        for row, (success, _, _) in pool.map(
            family_case, ((row, False) for row in sorted(local)), chunksize=4
        )
        if success
    )
    if joint != EXPECTED_JOINT:
        raise ValueError(f"Unexpected directed overlap projections: {joint}")
    print("after directed overlap:", len(joint), flush=True)
    coverage = tuple(result for _, result in pool.map(
        family_case, ((row, True) for row in joint), chunksize=4
    ))
    if coverage != EXPECTED_COVERAGE:
        raise ValueError(f"Unexpected coverage projections: {coverage}")
    print("coverage:", coverage, flush=True)


def replay(workers):
    counts = Counter()
    local = set()
    geometries = (row for row in allowed_geometries(8) if row[2] <= 1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, rows in pool.map(rank_batch, chunks(geometries, 48)):
            counts.update(stats)
            local.update(rows)
        local_by_shape = Counter(row[2:4] for row in local)
        if dict(counts) != EXPECTED_COUNTS or dict(local_by_shape) != EXPECTED_LOCAL:
            raise ValueError(f"Unexpected rank census: {counts}, {local_by_shape}")
        print("rank census:", dict(counts), "unique typed by pair/isolate:", local_by_shape, flush=True)
        verify_joint(pool, local)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    replay(parser.parse_args().workers)
