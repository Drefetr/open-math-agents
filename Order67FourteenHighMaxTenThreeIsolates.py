"""Rooted degree-ten projections with three isolated eight-spoke highs."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement
import json

from Order67FourteenHighMaxTenFourIsolates import automorphism_tables
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import independent, mask, triangle_free_atlas


SIZE = 11
ROOT = SIZE - 1
ISOLATE_COUNT = 3
EXPECTED = {
    (12, 8): {'roots': 120, 'global': 119, 'isolated': 18, 'marked': 18, 'refined': 0},
    (13, 8): {'roots': 120, 'global': 70, 'isolated': 8, 'marked': 8, 'refined': 0},
    (12, 7): {'roots': 1350, 'global': 1350, 'isolated': 758, 'marked': 758, 'refined': 0},
    (13, 7): {'roots': 1350, 'global': 361, 'isolated': 117, 'marked': 117, 'refined': 0},
}


def rooted_graphs(degree):
    """Normalize the independent spokes by their outside-neighborhood multiset."""
    outside = ROOT - degree
    for base in triangle_free_atlas(outside):
        symmetries = tuple(automorphism_tables(base))
        neighborhoods = tuple(s for s in range(1 << outside) if independent(base, s))
        for pattern in combinations_with_replacement(neighborhoods, degree):
            if any(tuple(sorted(table[s] for s in pattern)) < pattern for table in symmetries):
                continue
            spokes = tuple((s << degree) | (1 << ROOT) for s in pattern)
            tail = tuple((s << degree) | mask(v for v in range(degree) if pattern[v] & (1 << i))
                         for i, s in enumerate(base))
            yield (*spokes, *tail, (1 << degree) - 1)


def replay(order, degree):
    counts = Counter({'refined': 0})
    # The thirteen, degree-seven mode uses the already excluded two-spoke type.
    top_degree = 7 if (order, degree) == (13, 7) else 8
    for adj in rooted_graphs(degree):
        counts['roots'] += 1
        degrees = tuple(row.bit_count() for row in adj)
        caps = tuple(min(7, (10 if 4 <= h <= top_degree else 9) - h) for h in degrees)
        if min(caps) < 0:
            continue
        shape = HighProjection(adj, order, isolate_count=ISOLATE_COUNT, upper_lows=caps)
        top = shape.sums(caps)
        if shape.possible(shape.global_options, top):
            counts['global'] += 1
            if shape.possible(shape.isolated_options, top):
                counts['isolated'] += 1
                if shape.possible(shape.patterns(ROOT, caps[ROOT]), top):
                    counts['marked'] += 1
                    if shape.refine(ROOT, forbidden_type=None):
                        raise ValueError(f'Unexpected refined projection at order {order}: {adj}')
        HighProjection.patterns.cache_clear()
    expected = EXPECTED[order, degree]
    if dict(counts) != expected:
        raise ValueError(f'Expected {expected}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=(12, 13))
    parser.add_argument('--degree', type=int, choices=(7, 8), default=8,
                        help='bare high degree of the grade-ten root')
    args = parser.parse_args()
    print(json.dumps(replay(args.order, args.degree), sort_keys=True))
