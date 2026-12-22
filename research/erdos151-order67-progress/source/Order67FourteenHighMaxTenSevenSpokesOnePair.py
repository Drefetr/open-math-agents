"""Replay the seven eight-spoke mark exclusion with one bare pair."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from Order67FourteenHighMaxTenElevenEightSpokes import allowed_geometries
from Order67FourteenHighMaxTenNineEightSpokes import chunks, family_case, rank_batch


EXPECTED_COUNTS = {
    "shapes": 32422,
    "maximum": 31992,
    "isolates": 31893,
    "leaves": 1551,
    "grade_ten_roots": 6910,
    "refined": 29,
    "labels": 236175,
    "local": 53,
}
EXPECTED_LOCAL = {0: 31, 1: 2}
EXPECTED_JOINT = (
    ((6, 33, 65, 96, 96, 26, 28), (0, 0, 0, 2, 2, 0, 0), 1, 1, (7, 7, 7, 6, 6, 6, 6)),
)
EXPECTED_COVERAGE = (False, 59, {"nodes": 21, "missing_low_pair": 24})


def verify_joint(pool, local):
    outcomes = pool.map(family_case, ((row, False) for row in sorted(local)), chunksize=6)
    joint = tuple(row for row, (passed, _, _) in outcomes if passed)
    if joint != EXPECTED_JOINT:
        raise ValueError(f"Unexpected directed overlap projections: {joint}")
    print("after directed overlap:", joint, flush=True)
    _, coverage = family_case((joint[0], True))
    if coverage != EXPECTED_COVERAGE:
        raise ValueError(f"Unexpected coverage projection: {coverage}")
    print("coverage:", coverage, flush=True)


def replay(workers):
    counts = Counter()
    local = set()
    geometries = (row for row in allowed_geometries(7) if row[2] == 1)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, rows in pool.map(rank_batch, chunks(geometries, 48)):
            counts.update(stats)
            local.update(rows)
        local_by_isolates = Counter(row[3] for row in local)
        if dict(counts) != EXPECTED_COUNTS or dict(local_by_isolates) != EXPECTED_LOCAL:
            raise ValueError(f"Unexpected one-pair census: {counts}, {local_by_isolates}")
        print("one-pair rank census:", dict(counts), "unique by isolate count:", local_by_isolates, flush=True)
        verify_joint(pool, local)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    replay(parser.parse_args().workers)
