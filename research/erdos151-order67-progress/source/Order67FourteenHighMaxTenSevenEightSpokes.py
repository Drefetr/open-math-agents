"""Replay the seven-mark high-side census at independence twelve and bare degree ten."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from Order67FourteenHighMaxTenElevenEightSpokes import (
    HighProjection,
    allowed_geometries,
    screen_geometry,
)
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighTwelveDegreeNine import upper_leaf_gate


EXPECTED_RANKS = {
    'total': 167386,
    'shapes': 9819,
    'maximum': 9819,
    'isolates': 9819,
    'leaves': 9819,
    'grade_ten_roots': 46184,
    'refined': 782,
    'labels': 5357287,
    'local': 2230,
}
EXPECTED_TYPED = 1337


def rank_batch(batch):
    counts = Counter()
    records = set()
    for geometry in batch:
        counts['total'] += 1
        caps = tuple(min(7, 10 - degree) for degree in geometry[-1])
        if upper_leaf_gate(geometry, caps):
            records.update(screen_geometry(geometry, counts, independence=12))
        HighProjection.patterns.cache_clear()
    return counts, records


def passes_coverage(record):
    return overlap_search(record, independence=12, coverage=True)[0]


def replay_ranks(evaluate):
    counts = Counter()
    records = set()
    for local_counts, local_records in evaluate(rank_batch, chunks(allowed_geometries(7), 64)):
        counts.update(local_counts)
        records.update(local_records)
    print('Seven-mark rank census:', dict(counts), 'unique labels:', len(records), flush=True)
    if counts != EXPECTED_RANKS or len(records) != EXPECTED_TYPED:
        raise ValueError('Unexpected seven-mark rank census')
    return tuple(sorted(records))


def replay(evaluate, ranks_only):
    ranked = replay_ranks(evaluate)
    if ranks_only:
        return
    outcomes = evaluate(passes_coverage, ranked)
    for index, (record, passed) in enumerate(zip(ranked, outcomes, strict=True), 1):
        if passed:
            raise ValueError(f'Seven-mark common-low survivor: {record}')
        if index % 128 == 0:
            print('Coverage records checked:', index, flush=True)
    print('Seven-mark joint common-low survivors: 0', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, choices=range(1, 7), default=1)
    parser.add_argument('--ranks-only', action='store_true')
    args = parser.parse_args()
    if args.workers == 1:
        replay(map, args.ranks_only)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            replay(pool.map, args.ranks_only)


if __name__ == '__main__':
    main()
