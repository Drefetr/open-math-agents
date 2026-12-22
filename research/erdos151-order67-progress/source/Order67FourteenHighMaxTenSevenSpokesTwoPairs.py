"""Replay the seven eight-spoke mark exclusion with two bare pairs."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from Order67FourteenHighMaxTenElevenEightSpokes import allowed_geometries
from Order67FourteenHighMaxTenNineEightSpokes import chunks, rank_batch


EXPECTED_COUNTS = {
    "shapes": 5610,
    "maximum": 4327,
    "isolates": 4296,
    "leaves": 96,
    "grade_ten_roots": 389,
}


def replay(workers):
    counts = Counter()
    geometries = (row for row in allowed_geometries(7) if row[2] == 2)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, rows in pool.map(rank_batch, chunks(geometries, 48)):
            counts.update(stats)
            if rows:
                raise ValueError(f"Unexpected typed local projections: {sorted(rows)}")
    if dict(counts) != EXPECTED_COUNTS:
        raise ValueError(f"Unexpected two-pair rank census: {counts}")
    print("two-pair rank census:", dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3)
    replay(parser.parse_args().workers)
