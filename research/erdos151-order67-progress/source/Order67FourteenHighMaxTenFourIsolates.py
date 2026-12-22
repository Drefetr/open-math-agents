"""Grade-ten rooted projections with four isolated eight-spoke highs."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement, permutations
import json
from math import prod

from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighSixXSevenUsedGradeTen import independent, mask, triangle_free_atlas
from Order67TerminalScreen import vertices


SIZE = 10
ROOT = SIZE - 1
ISOLATE_COUNT = 4
EXPECTED = {
    (12, 7): {'roots': 90, 'global': 90, 'isolated': 33, 'marked': 33, 'refined': 0},
    (13, 7): {'roots': 90, 'global': 70, 'isolated': 19, 'marked': 19, 'refined': 0},
    (12, 6): {'roots': 762, 'global': 762, 'isolated': 578, 'marked': 570, 'refined': 1,
              'potential-labels': 262144, 'nodes': 9049, 'local': 1},
    (13, 6): {'roots': 762, 'global': 442, 'isolated': 300, 'marked': 300, 'refined': 1,
              'potential-labels': 262144, 'nodes': 1105, 'local': 1},
}


def automorphism_tables(adj):
    """Permute neighborhood masks by each nonidentity graph automorphism."""
    labels = tuple(range(len(adj)))
    for image in permutations(labels):
        if image == labels:
            continue
        mapping = tuple(mask(image[v] for v in vertices(s)) for s in range(1 << len(adj)))
        if all(mapping[row] == adj[image[v]] for v, row in enumerate(adj)):
            yield mapping


def rooted_graphs(degree):
    """Fix the root and normalize its independent spokes as a multiset."""
    outside = ROOT - degree
    for base in triangle_free_atlas(outside):
        symmetries = tuple(automorphism_tables(base))
        neighborhoods = tuple(s for s in range(1 << outside) if independent(base, s))
        for pattern in combinations_with_replacement(neighborhoods, degree):
            if any(tuple(sorted(table[s] for s in pattern)) < pattern for table in symmetries):
                continue
            spokes = tuple((row << degree) | (1 << ROOT) for row in pattern)
            tail = tuple((row << degree) | mask(v for v in range(degree) if pattern[v] & (1 << i))
                         for i, row in enumerate(base))
            yield (*spokes, *tail, (1 << degree) - 1)


def high_caps(degrees, top_degree):
    return tuple(min(7, (10 if 4 <= h <= top_degree else 9) - h) for h in degrees)


def minimum_thresholds(options):
    """For existence, keep the smallest required low sum at each support."""
    thresholds = {}
    for option in options:
        support = option.support
        thresholds[support] = min(option.required, thresholds.get(support, option.required))
    return thresholds


def exact_lows(shape, domains, counts):
    """Enumerate exact labelings, pruning by the upper sums of partial labelings."""
    global_check = minimum_thresholds(shape.global_options)
    isolate_check = minimum_thresholds(shape.isolated_options)
    checks = [global_check, isolate_check]
    per_type = []
    for mark, domain in enumerate(domains):
        degree = shape.degrees[mark]
        tables = {c: ({0: 0} if c + degree == 6 else minimum_thresholds(shape.patterns(mark, c)))
                  for c in domain}
        per_type.append(tables)
        union = {}
        for options in tables.values():
            for support, lower in options.items():
                union[support] = min(lower, union.get(support, lower))
        checks.append(union)

    supports = {s for check in checks for s in check}
    lows = list(map(max, domains))
    sums = [0] * (1 << SIZE)
    for support in supports:
        sums[support] = sum(lows[v] for v in vertices(support))
    touched = tuple(tuple(s for s in supports if s & (1 << v)) for v in range(SIZE))
    variables = sorted((v for v in range(SIZE) if len(domains[v]) > 1),
                       key=lambda v: (-len(touched[v]), len(domains[v]), v))

    def visit(index):
        counts['nodes'] += 1
        if any(not any(sums[s] >= lower for s, lower in check.items()) for check in checks):
            return
        if index == len(variables):
            counts['local'] += 1
            yield tuple(lows)
            return
        mark = variables[index]
        upper, union = lows[mark], checks[mark + 2]
        for value in domains[mark]:
            change = value - lows[mark]
            lows[mark] = value
            for support in touched[mark]:
                sums[support] += change
            checks[mark + 2] = per_type[mark][value]
            yield from visit(index + 1)
        for support in touched[mark]:
            sums[support] += upper - lows[mark]
        lows[mark] = upper
        checks[mark + 2] = union

    yield from visit(0)


def verify_six_neighbor_exit(shape, lows):
    expected_adj = (576, 576, 640, 640, 768, 768, 3, 12, 48, 63)
    if shape.adj != expected_adj or lows != (7,) * 9 + (4,):
        raise ValueError(f'Unexpected exact projection: {shape.adj}, lows {lows}')
    sums = shape.sums(lows)
    for mark, peer in ((6, 7), (7, 6)):
        expected_support = shape.adj[mark] | (1 << peer) | (1 << 8)
        options = shape.available(shape.patterns(mark, 7), sums)
        if not options or not all((row.n, row.support, row.z, row.r) == (12, expected_support, 4, 4)
                                  and sums[row.support] == row.raw_floor for row in options):
            raise ValueError(f'Unexpected terminal at outer mark {mark}: {options}')
    # These marks choose one another and share four new isolates across three low swaps.


def replay(order, degree):
    counts = Counter({'refined': 0})
    for adj in rooted_graphs(degree):
        counts['roots'] += 1
        caps = high_caps(tuple(row.bit_count() for row in adj), degree)
        shape = HighProjection(adj, order, isolate_count=ISOLATE_COUNT, upper_lows=caps)
        if order == 13:
            shape.global_options = tuple(row for row in shape.global_options
                                         if row.support.bit_count() + row.z >= 9)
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
                        if degree == 7:
                            raise ValueError(f'Unexpected refined projection at order {order}: {adj}')
                        counts['potential-labels'] += prod(map(len, domains))
                        for lows in exact_lows(shape, domains, counts):
                            verify_six_neighbor_exit(shape, lows)
        HighProjection.patterns.cache_clear()
    expected = EXPECTED[order, degree]
    if dict(counts) != expected:
        raise ValueError(f'Expected {expected}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=(12, 13))
    parser.add_argument('--degree', type=int, choices=(6, 7), default=7,
                        help='bare high degree of the grade-ten root')
    args = parser.parse_args()
    print(json.dumps(replay(args.order, args.degree), sort_keys=True))
