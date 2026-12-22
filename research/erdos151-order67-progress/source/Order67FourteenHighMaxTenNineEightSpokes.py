"""Rank, directed overlap and low coverage for nine eight-spoke highs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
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
EXPECTED_TWELVE = {
    "shapes": 13296,
    "maximum": 13296,
    "isolates": 13296,
    "leaves": 498,
    "grade_ten_roots": 1678,
    "refined": 60,
    "labels": 19477,
    "local": 82,
}
EXPECTED_TWELVE_OVERLAP = (
    ((0, 0, 16, 16, 12), (2, 2, 1, 2, 2), 0, 0, (7, 7, 7, 6, 6)),
    ((6, 9, 17, 18, 12), (1, 1, 1, 1, 1), 2, 0, (7, 7, 7, 7, 7)),
)
EXPECTED_TWELVE_COVERAGE = (
    (False, 40, {"nodes": 62, "missing_low_pair": 48, "overlap": 16}),
    (False, 64, {"nodes": 3721, "missing_low_pair": 2924, "overlap": 140}),
)


def chunks(items, size):
    entries = iter(items)
    while batch := tuple(islice(entries, size)):
        yield batch


def rank_batch(geometries, *, independence=13):
    count = Counter()
    typed = set()
    for geometry in geometries:
        typed.update(screen_geometry(geometry, count, independence=independence))
        HighProjection.patterns.cache_clear()
    return dict(count), typed


def family_case(task, *, independence=13):
    case, coverage = task
    return case, family.overlap_search(case, independence=independence, coverage=coverage)


def replay(workers, independence):
    counts = Counter()
    local = set()
    expected_counts = EXPECTED_TWELVE if independence == 12 else EXPECTED_COUNTS
    expected_local = 58 if independence == 12 else 538
    expected_overlap = EXPECTED_TWELVE_OVERLAP if independence == 12 else EXPECTED_OVERLAP
    expected_coverage = EXPECTED_TWELVE_COVERAGE if independence == 12 else EXPECTED_COVERAGE
    rank = partial(rank_batch, independence=independence)
    check_family = partial(family_case, independence=independence)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        batches = chunks(allowed_geometries(MARK_COUNT), 64)
        for stats, rows in pool.map(rank, batches):
            counts.update(stats)
            local.update(rows)
        if dict(counts) != expected_counts or len(local) != expected_local:
            raise ValueError(f"Unexpected rank census: {counts}, {len(local)} unique")
        print("rank census:", dict(counts), "unique typed:", len(local), flush=True)

        joint = tuple(
            case
            for case, (success, _, _) in pool.map(
                check_family, ((case, False) for case in sorted(local)), chunksize=8
            )
            if success
        )
        if joint != expected_overlap:
            raise ValueError(f"Unexpected overlap projections: {joint}")
        print("after overlap:", joint, flush=True)

        coverage = tuple(check_family((case, True))[1] for case in joint)
        if coverage != expected_coverage:
            raise ValueError(f"Unexpected coverage projections: {coverage}")
        print("coverage:", coverage, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    args = parser.parse_args()
    replay(args.workers, args.independence)
