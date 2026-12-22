"""Exact type and terminal replay for six isolated eight-spoke highs at independence twelve or thirteen."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import FLOOR, independent_masks, vertices


SIZE = 8
FULL = (1 << SIZE) - 1
ISOLATES = 6
MAXIMUM = -1
EXPECTED = {
    12: {
        'graphs': 410, 'marked-geometry': 222, 'global': 222, 'isolated': 207,
        'marks': 329, 'mark-option': 19, 'refined': 2,
    },
    13: {
        'graphs': 410, 'marked-geometry': 222, 'global': 221, 'isolated': 206,
        'marks': 326, 'mark-option': 44, 'refined': 16, 'typed': 240640,
        'global-isolated': 24352, 'local': 196, 'leaf-exit': 194, 'center-exit': 2,
    },
}


class Option(NamedTuple):
    support: int
    n: int
    z: int
    r: int
    raw_floor: int
    required: int


class HighProjection:
    def __init__(self, adj, order, *, isolate_count=ISOLATES, upper_lows=None):
        self.adj = adj
        self.order = order
        self.isolate_count = isolate_count
        self.degrees = tuple(row.bit_count() for row in adj)
        self.caps = (upper_lows if upper_lows is not None else
                     tuple(min(6 if h == 3 else 7, 10 - h) for h in self.degrees))
        full = (1 << len(adj)) - 1
        self.supports = tuple((s, tuple(vertices(s))) for s in independent_masks(adj, full))
        self.contexts = []
        for support, chosen in self.supports:
            crosses = tuple((row & support).bit_count() for row in adj)
            omitted = tuple(vertices(full ^ support))
            base = sum(self.degrees[v] - 5 for v in chosen)
            excess = sum(max(0, crosses[v] - 2) for v in omitted)
            shortage = sum(max(0, 2 - crosses[v]) for v in omitted)
            top = sum(self.caps[v] for v in chosen)
            self.contexts.append((support, len(chosen), base, excess, shortage, crosses, top))
        self.global_options = self.patterns(MAXIMUM, 0)
        self.isolated_options = self.patterns(None, 8)

    def sums(self, lows):
        return {s: sum(lows[v] for v in chosen) for s, chosen in self.supports}

    @cache
    def patterns(self, mark, low):
        degree = self.degrees[mark] if mark is not None and mark >= 0 else 0
        orders = (self.order,) if mark == MAXIMUM else range(max(9, degree + low), self.order + 1)
        options = []
        for n in orders:
            moves = n - degree - low
            for support, count, base, excess, shortage, crosses, top in self.contexts:
                e, q = excess, shortage
                r = 0
                other_isolates = self.isolate_count
                t_max = n
                z_max = self.isolate_count
                if mark != MAXIMUM:
                    if mark is None:
                        kept = 0
                        other_isolates -= 1
                    else:
                        if support & 1 << mark:
                            continue
                        kept = crosses[mark]
                        e -= max(0, kept - 2)
                        q -= max(0, 2 - kept)
                    lost = degree - kept
                    if lost > moves:
                        continue
                    r = max(0, low - moves + lost)
                    e += max(0, kept + r - 2)
                    t_max = min(n - r, degree + 2 * moves - lost)
                    z_max = min(other_isolates, 2 * moves)
                for z in range(z_max + 1):
                    t = count + z
                    if t > t_max:
                        continue
                    # Both tests are lower bounds on the selected non-isolates' low sum.
                    sigma = q + 2 * (other_isolates - z)
                    raw_floor = FLOOR[n] + e - (5 * n + base + 3 * z)
                    cap_floor = FLOOR[n] + 8 * count + sigma - (5 * n + 28 + t - r)
                    required = max(raw_floor, cap_floor)
                    if required <= top:
                        options.append(Option(support, n, z, r, raw_floor, required))
        return tuple(options)

    def refine(self, mark, *, forbidden_type=(7, 3)):
        domains = tuple((self.caps[i],) if i == mark else
                        tuple(c for c in range(max(0, 6 - h), self.caps[i] + 1)
                              if (h, c) != forbidden_type) for i, h in enumerate(self.degrees))
        while True:
            sums = self.sums(tuple(map(max, domains)))
            if not self.possible(self.global_options, sums) or not self.possible(self.isolated_options, sums):
                return ()
            updated = tuple(tuple(c for c in domain if h + c == 6 or self.possible(self.patterns(i, c), sums))
                            for i, (h, domain) in enumerate(zip(self.degrees, domains)))
            if not all(updated):
                return ()
            if updated == domains:
                return updated
            domains = updated

    @staticmethod
    def possible(options, sums):
        return any(sums[row.support] >= row.required for row in options)

    @staticmethod
    def available(options, sums):
        return tuple(row for row in options if sums[row.support] >= row.required)

    def verify_exit(self, lows, sums, actual):
        hubs = tuple(v for v, (h, c) in enumerate(zip(self.degrees, lows)) if h + c == 10)
        if len(hubs) != 2:
            raise ValueError(f'Unexpected grade-ten vertices in {self.adj} with lows {lows}')
        hub_set = sum(1 << v for v in hubs)
        isolate_rows = self.available(self.isolated_options, sums)
        if not isolate_rows or any(row.support.bit_count() + row.z != 2 * (row.n - 8) for row in isolate_rows):
            raise ValueError(f'Isolate terminal not obtained by low swaps in {self.adj} with lows {lows}')
        if any(self.degrees[i] == 2 and lows[i] == 7 and self.adj[i] == hub_set
               and all((row.n, row.support, row.z, row.r) == (12, hub_set, 6, 4)
                       and row.raw_floor == sums[row.support] for row in actual[i])
               for i in range(SIZE)):
            for row in isolate_rows:
                if (row.n, row.support, row.z) == (11, hub_set, 4) or (row.n, row.z) == (12, 5):
                    continue
                raise ValueError(f'Unexpected isolate terminal in leaf case: {row}')
            return 'leaf-exit'
        for mark in hubs:
            mate = hub_set ^ (1 << mark)
            if not all(row.n == 13 and row.z == ISOLATES and row.support & mate
                       and row.raw_floor == sums[row.support] for row in actual[mark]):
                raise ValueError(f'Unexpected center terminal in {self.adj} with lows {lows}')
        if not all(row.n == 12 and (row.z >= 5 or row.z == 4 and row.support & hub_set)
                   for row in isolate_rows):
            raise ValueError(f'Unexpected isolate terminal in center case for {self.adj} with lows {lows}')
        return 'center-exit'


def verify_complete_bipartite_shape(adj, degrees, mark):
    centers = sum(1 << v for v, degree in enumerate(degrees) if degree == 6)
    if centers.bit_count() != 2 or not centers & (1 << mark):
        raise ValueError(f'Unexpected surviving marked geometry: {adj}, mark {mark}')
    for v, row in enumerate(adj):
        expected_neighbors = FULL ^ centers if centers & (1 << v) else centers
        if row != expected_neighbors:
            raise ValueError(f'Unexpected edges at vertex {v} of {adj}')


def replay(order):
    counts = Counter()
    for adj in triangle_free_atlas(SIZE):
        counts['graphs'] += 1
        shape = HighProjection(adj, order)
        marks = tuple(i for i, h in enumerate(shape.degrees) if 4 <= h <= 6)
        if not marks:
            continue
        counts['marked-geometry'] += 1
        top = shape.sums(shape.caps)
        if not shape.possible(shape.global_options, top):
            continue
        counts['global'] += 1
        if not shape.possible(shape.isolated_options, top):
            continue
        counts['isolated'] += 1
        for mark in marks:
            counts['marks'] += 1
            if not shape.possible(shape.patterns(mark, shape.caps[mark]), top):
                continue
            counts['mark-option'] += 1
            domains = shape.refine(mark)
            if not domains:
                continue
            counts['refined'] += 1
            if order == 12:
                verify_complete_bipartite_shape(adj, shape.degrees, mark)
                continue
            for lows in product(*domains):
                counts['typed'] += 1
                sums = shape.sums(lows)
                if not shape.possible(shape.global_options, sums) or not shape.possible(shape.isolated_options, sums):
                    continue
                counts['global-isolated'] += 1
                actual = tuple(shape.available(shape.patterns(i, c), sums) if c + h >= 7 else ()
                               for i, (h, c) in enumerate(zip(shape.degrees, lows)))
                if any(c + h >= 7 and not options
                       for h, c, options in zip(shape.degrees, lows, actual)):
                    continue
                counts['local'] += 1
                counts[shape.verify_exit(lows, sums, actual)] += 1
    HighProjection.patterns.cache_clear()
    expected = EXPECTED[order]
    if dict(counts) != expected:
        raise ValueError(f'Expected {expected}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=tuple(EXPECTED))
    args = parser.parse_args()
    print(json.dumps(replay(args.order), sort_keys=True))
