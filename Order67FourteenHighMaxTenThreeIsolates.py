"""Rooted degree-ten projections with three isolated eight-spoke highs."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import prod
from typing import NamedTuple

from Order67FourteenHighMaxTenFourIsolates import automorphism_tables
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import independent, mask, triangle_free_atlas
from Order67TerminalScreen import vertices


SIZE = 11
ROOT = SIZE - 1
ISOLATE_COUNT = 3
ISOLATES = tuple(range(SIZE, SIZE + ISOLATE_COUNT))
LOW_GOOD_TYPES = {(9, 6), (9, 7), (10, 5), (10, 6)}
EXPECTED = {
    (12, 8): {'roots': 120, 'global': 119, 'isolated': 18, 'marked': 18, 'refined': 0},
    (13, 8): {'roots': 120, 'global': 70, 'isolated': 8, 'marked': 8, 'refined': 0},
    (12, 7): {'roots': 1350, 'global': 1350, 'isolated': 758, 'marked': 758, 'refined': 0},
    (13, 7): {'roots': 1350, 'global': 361, 'isolated': 117, 'marked': 117, 'refined': 0},
    (12, 6): {'roots': 11841, 'global': 11813, 'isolated': 9607, 'marked': 8942, 'refined': 5,
              'potential-labels': 6094848, 'nodes': 10389, 'local': 5, 'directed-exit': 5,
              'pair-options': [(1, 4), (1, 1), (2, 3), (2, 1), (1, 3)]},
    (13, 6): {'roots': 11841, 'global': 1662, 'isolated': 1000, 'marked': 1000, 'refined': 2,
              'potential-labels': 2949120, 'nodes': 252, 'local': 2, 'directed-exit': 2,
              'pair-options': [(1, 4), (1, 3)]},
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


def low_caps(degrees, top_degree):
    return tuple(min(7, (10 if 4 <= h <= top_degree else 9) - h) for h in degrees)


def four_spoke_shape(adj, order, caps):
    shape = HighProjection(adj, order, isolate_count=ISOLATE_COUNT, upper_lows=caps)
    if order == 13:
        # A width-eight maximum forces a unique grade-ten high of type (10,6).
        shape.global_options = tuple(option for option in shape.global_options
                                     if option.support.bit_count() + option.z >= 9)
    return shape


def minimum_low_sums(options):
    minimum = {}
    for support, lower in options:
        minimum[support] = min(lower, minimum.get(support, lower))
    return tuple(sorted(minimum.items(), key=lambda item: item[1]))


def support_requirements(options):
    return minimum_low_sums((option.support, option.required) for option in options)


def exact_low_labels(shape, domains, counts):
    """Test each prefix using componentwise maxima for its unassigned lows."""
    requirements = [support_requirements(shape.global_options), support_requirements(shape.isolated_options)]
    by_mark = []
    for mark, domain in enumerate(domains):
        type_requirements = {}
        for low in domain:
            if low + shape.degrees[mark] == 6:
                type_requirements[low] = ((0, 0),)
            else:
                type_requirements[low] = support_requirements(shape.patterns(mark, low))
        by_mark.append(type_requirements)
        requirements.append(minimum_low_sums(row for options in type_requirements.values() for row in options))

    supports = {support for options in requirements for support, _ in options}
    lows = list(map(max, domains))
    sums = {support: sum(lows[v] for v in vertices(support)) for support in supports}
    affected = [tuple(s for s in supports if s & (1 << v)) for v in range(SIZE)]
    variables = sorted((v for v in range(SIZE) if len(domains[v]) > 1),
                       key=lambda v: (-len(affected[v]), len(domains[v]), v))

    def visit(index):
        counts['nodes'] += 1
        if any(not any(sums[s] >= lower for s, lower in options) for options in requirements):
            return
        if index == len(variables):
            counts['local'] += 1
            yield tuple(lows)
            return
        mark = variables[index]
        previous = lows[mark]
        optimistic = requirements[mark + 2]
        for low in domains[mark]:
            for support in affected[mark]:
                sums[support] += low - lows[mark]
            lows[mark] = low
            requirements[mark + 2] = by_mark[mark][low]
            yield from visit(index + 1)
        for support in affected[mark]:
            sums[support] += previous - lows[mark]
        lows[mark] = previous
        requirements[mark + 2] = optimistic

    yield from visit(0)


class Terminal(NamedTuple):
    support: int
    allowance: int
    moves: int
    swapped: int


def marked_terminals(shape, lows, sums, mark):
    degree = shape.degrees[mark]
    old = shape.adj[mark]
    choices = set()
    for option in shape.available(shape.patterns(mark, lows[mark]), sums):
        moves = option.n - degree - lows[mark]
        count = option.support.bit_count() + option.z
        for isolates in combinations(ISOLATES, option.z):
            support = option.support | mask(isolates)
            swapped = support & ~old if count == degree + 2 * moves else 0
            choices.add(Terminal(support, sums[option.support] - option.raw_floor, moves, swapped))
    return tuple(sorted(choices))


def witness_allows(mark, terminal, other, low_good):
    if not other.support & (1 << mark):
        return True
    common = (other.support & terminal.swapped & low_good).bit_count()
    return common <= terminal.moves + other.allowance


def verify_four_spoke(adj, degrees, order, domains, counts, pairs):
    caps = low_caps(degrees, 6)
    domains = tuple(tuple(low for low in domain if low <= cap) for domain, cap in zip(domains, caps))
    if not all(domains):
        return
    shape = four_spoke_shape(adj, order, caps)
    for lows in exact_low_labels(shape, domains, counts):
        sums = shape.sums(lows)
        low_good = mask(ISOLATES) | mask(v for v, (h, c) in enumerate(zip(degrees, lows))
                                         if (h + c, c) in LOW_GOOD_TYPES)
        left = marked_terminals(shape, lows, sums, 0)
        right = marked_terminals(shape, lows, sums, 6)
        if not left or not right:
            raise ValueError(f'Missing marked options in exact labeling {adj}, {lows}')
        if any(witness_allows(0, a, b, low_good) and witness_allows(6, b, a, low_good)
               for a in left for b in right):
            raise ValueError(f'Unexpected compatible terminals in exact labeling {adj}, {lows}')
        counts['directed-exit'] += 1
        pairs.append((len(left), len(right)))


def replay(order, degree):
    counts = Counter({'refined': 0})
    pairs = []
    # At thirteen, the lower marked degree modes can use the earlier exclusions.
    top_degree = {6: 6, 7: 7}.get(degree, 8) if order == 13 else 8
    for adj in rooted_graphs(degree):
        counts['roots'] += 1
        degrees = tuple(row.bit_count() for row in adj)
        caps = low_caps(degrees, top_degree)
        if min(caps) < 0:
            continue
        shape = (four_spoke_shape(adj, order, caps) if degree == 6 else
                 HighProjection(adj, order, isolate_count=ISOLATE_COUNT, upper_lows=caps))
        top = shape.sums(caps)
        if shape.possible(shape.global_options, top):
            counts['global'] += 1
            if shape.possible(shape.isolated_options, top):
                counts['isolated'] += 1
                if shape.possible(shape.patterns(ROOT, caps[ROOT]), top):
                    counts['marked'] += 1
                    domains = shape.refine(ROOT, forbidden_type=None)
                    if domains:
                        counts['refined'] += 1
                        if degree != 6:
                            raise ValueError(f'Unexpected refined projection at order {order}: {adj}')
                        counts['potential-labels'] += prod(map(len, domains))
                        verify_four_spoke(adj, degrees, order, domains, counts, pairs)
        HighProjection.patterns.cache_clear()
    result = dict(counts)
    if degree == 6:
        result['pair-options'] = pairs
    expected = EXPECTED[order, degree]
    if result != expected:
        raise ValueError(f'Expected {expected}, found {result}')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=(12, 13))
    parser.add_argument('--degree', type=int, choices=(6, 7, 8), default=8,
                        help='bare high degree of the grade-ten root')
    args = parser.parse_args()
    print(json.dumps(replay(args.order, args.degree), sort_keys=True))
