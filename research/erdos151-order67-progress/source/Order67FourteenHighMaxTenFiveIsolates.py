"""Bare high projections and swap compatibility with five isolated eight-spoke highs."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from typing import NamedTuple

from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas


SIZE = 9
ISOLATES = tuple(range(SIZE, 14))
ISOLATE_MASK = mask(ISOLATES)
EXPECTED = {
    12: {
        'graphs': 1897, 'geometry': 446, 'global': 446, 'isolated': 354,
        'marks': 464, 'marked': 231, 'refined': 13, 'typed': 811008,
        'global-isolated': 112233, 'local': 207, 'survives': 0,
    },
    13: {
        'graphs': 1897, 'geometry': 446, 'global': 371, 'isolated': 304,
        'marks': 365, 'marked': 240, 'refined': 23, 'typed': 1302528,
        'global-isolated': 11983, 'local': 211, 'survives': 0,
    },
}


class Terminal(NamedTuple):
    support: int
    allowance: int
    moves: int
    swapped_highs: int


@cache
def isolate_subsets(mark, count):
    return tuple(mask(group) for group in combinations(tuple(v for v in ISOLATES if v != mark), count))


def terminal_domains(shape, lows, sums, ordinary, isolated):
    """Expand equivalent isolates into distinct labels for directed choices."""
    for mark in range(SIZE + len(ISOLATES)):
        if mark < SIZE:
            degree = shape.degrees[mark]
            grade = degree + lows[mark]
            if grade < 7:
                continue
            old, options = shape.adj[mark], ordinary[mark]
        else:
            degree, grade = 0, 8
            old, options = 0, isolated
        rows = set()
        for option in options:
            moves = option.n - grade
            high_count = option.support.bit_count() + option.z
            all_low_swaps = high_count == degree + 2 * moves
            for extra in isolate_subsets(mark, option.z):
                support = option.support | extra
                swapped = support & ~old if all_low_swaps else 0
                rows.add(Terminal(support, sums[option.support] - option.raw_floor, moves, swapped))
        yield mark, tuple(sorted(rows))


def compatible_domains(domains, low_good):
    """Repeatedly remove terminal options lacking a compatible option elsewhere."""
    def compatible(i, left, j, right):
        forward = (left.support & right.swapped_highs & low_good).bit_count()
        reverse = (right.support & left.swapped_highs & low_good).bit_count()
        return (not left.support & (1 << j) or forward <= right.moves + left.allowance) and (
            not right.support & (1 << i) or reverse <= left.moves + right.allowance)

    while True:
        remaining = {}
        for mark, choices in domains.items():
            viable = tuple(row for row in choices if all(
                any(compatible(mark, row, other, peer) for peer in peers)
                for other, peers in domains.items() if other != mark))
            if not viable:
                return False
            remaining[mark] = viable
        if remaining == domains:
            return True
        domains = remaining


def exact_labels(shape, domains, counts):
    for lows in product(*domains):
        counts['typed'] += 1
        sums = shape.sums(lows)
        if not shape.possible(shape.global_options, sums):
            continue
        isolated = shape.available(shape.isolated_options, sums)
        if not isolated:
            continue
        counts['global-isolated'] += 1
        grades = tuple(h + c for h, c in zip(shape.degrees, lows))
        ordinary = tuple(shape.available(shape.patterns(i, c), sums) if b >= 7 else ()
                         for i, (b, c) in enumerate(zip(grades, lows)))
        if any(b >= 7 and not options for b, options in zip(grades, ordinary)):
            continue
        counts['local'] += 1
        low_good = mask(i for i, b in enumerate(grades) if b == 10) | ISOLATE_MASK
        terminals = dict(terminal_domains(shape, lows, sums, ordinary, isolated))
        if compatible_domains(terminals, low_good):
            raise ValueError(f'Directed compatibility survivor: {shape.adj}, lows {lows}')


def replay(order, progress=False):
    counts = Counter({'survives': 0})
    for adj in triangle_free_atlas(SIZE):
        counts['graphs'] += 1
        degrees = tuple(row.bit_count() for row in adj)
        marks = tuple(i for i, h in enumerate(degrees) if h in (5, 6))
        if not marks:
            continue
        counts['geometry'] += 1
        caps = tuple(min(7, (10 if h in (5, 6) else 9) - h) for h in degrees)
        shape = HighProjection(adj, order, isolate_count=len(ISOLATES), upper_lows=caps)
        top = shape.sums(caps)
        if not shape.possible(shape.global_options, top):
            continue
        counts['global'] += 1
        if not shape.possible(shape.isolated_options, top):
            continue
        counts['isolated'] += 1
        for mark in marks:
            counts['marks'] += 1
            if not shape.possible(shape.patterns(mark, caps[mark]), top):
                continue
            counts['marked'] += 1
            domains = shape.refine(mark, forbidden_type=None)
            if not domains:
                continue
            counts['refined'] += 1
            exact_labels(shape, domains, counts)
            if progress and counts['refined'] % 5 == 0:
                print(json.dumps(dict(counts), sort_keys=True), flush=True)
        HighProjection.patterns.cache_clear()
    expected = EXPECTED[order]
    if dict(counts) != expected:
        raise ValueError(f'Expected {expected}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=tuple(EXPECTED))
    parser.add_argument('--progress', action='store_true')
    args = parser.parse_args()
    print(json.dumps(replay(args.order, args.progress), sort_keys=True))
