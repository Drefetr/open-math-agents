"""Rank, directed overlap and low coverage for nine eight-spoke highs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import islice

from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenElevenEightSpokes import allowed_geometries, screen_geometry
import Order67FourteenHighMaxTenTenEightSpokes as family


MARK_COUNT = 9
EXPECTED_COUNTS = {
    "shapes": 13296,
    "maximum": 13213,
    "isolates": 13213,
    "leaves": 744,
    "grade_ten_roots": 2510,
    "refined": 334,
    "labels": 111055,
    "local": 889,
}
EXPECTED_OVERLAP = (
    ((0, 0, 0, 16, 8), (2, 2, 2, 1, 2), 0, 0, (7, 7, 7, 7, 7)),
    ((0, 0, 16, 16, 12), (2, 2, 1, 2, 2), 0, 0, (7, 7, 7, 6, 6)),
)
EXPECTED_COVERAGE = (
    (True, 44, {"nodes": 16}),
    (False, 40, {"nodes": 62, "missing_low_pair": 48, "overlap": 17}),
)


def chunks(items, size):
    entries = iter(items)
    while batch := tuple(islice(entries, size)):
        yield batch


def rank_batch(geometries):
    count = Counter()
    typed = set()
    for geometry in geometries:
        typed.update(screen_geometry(geometry, count))
        HighProjection.patterns.cache_clear()
    return dict(count), typed


def family_case(task):
    case, coverage = task
    return case, family.overlap_search(case, coverage=coverage)


def replay(workers):
    counts = Counter()
    local = set()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        batches = chunks(allowed_geometries(MARK_COUNT), 64)
        for stats, rows in pool.map(rank_batch, batches):
            counts.update(stats)
            local.update(rows)
        if dict(counts) != EXPECTED_COUNTS or len(local) != 538:
            raise ValueError(f"Unexpected rank census: {counts}, {len(local)} unique")
        print("rank census:", dict(counts), "unique typed:", len(local), flush=True)

        joint = tuple(
            case
            for case, (success, _, _) in pool.map(
                family_case, ((case, False) for case in sorted(local)), chunksize=8
            )
            if success
        )
        if joint != EXPECTED_OVERLAP:
            raise ValueError(f"Unexpected overlap projections: {joint}")
        print("after overlap:", joint, flush=True)

        coverage = tuple(family_case((case, True))[1] for case in joint)
        if coverage != EXPECTED_COVERAGE:
            raise ValueError(f"Unexpected coverage projections: {coverage}")
        print("coverage:", coverage, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    replay(parser.parse_args().workers)
