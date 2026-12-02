"""Replay eight X and one V after excluding the deficit-four terminals."""

import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from runpy import run_module
from types import SimpleNamespace

from Order67FourteenHighSevenXNoLowerFive import PureXProjection, c_domains
from Order67FourteenHighSevenXSoleVBroad import PROFILES as CATALOGUE, TYPE_DEGREE
from Order67TerminalScreen import Projection, RESIDUAL, vertices


X = tuple(range(8))
V = (8,)
GENERIC = tuple(range(9, 14))
X_MASK = (1 << len(X)) - 1
V_MASK = 1 << V[0]
FIXED_LOWS = {1: 8, 2: 7, 3: 7, 4: 6}
PROFILES = {name: row for name, row in CATALOGUE.items()
            if 'P' not in row.types and row.shortage > 0}

FIELDS = ('row_patterns', 'column_normalized', 'cuts', 'graphs', 'no_local', 'joint',
          'optimistic', 'terminal', 'incidence', 'cover', 'baseline_pass', 'witness_fail',
          'residue', 'strong_terminal')
EXPECTED = {
    '6:4': (9, 130950, 301, 182685, 182672, 307, 0, 169, 685, 6, 135, 135, 0, 0),
    '5A:3': (7, 285400, 3028, 161776, 161601, 597, 184, 236, 1320, 8, 94, 92, 2, 10),
    '5C:1': (1, 22825, 266, 2120, 2120, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    '5C:2': (3, 228110, 2389, 27481, 27481, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    '5D:2': (3, 126675, 1360, 29395, 29393, 6, 0, 0, 0, 0, 6, 6, 0, 0),
    '5Q:1': (1, 22825, 266, 2120, 2120, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    '4AA:2': (3, 241559, 5835, 37817, 37167, 1631, 894, 490, 1756, 29, 224, 181, 43, 215),
    '4AC:1': (1, 107412, 5164, 11505, 11478, 76, 76, 0, 0, 0, 0, 0, 0, 0),
    '4AD:1': (1, 60475, 2947, 9360, 9271, 101, 89, 0, 0, 0, 12, 12, 0, 0),
    '4RC:1': (1, 29410, 1461, 4190, 4190, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    '4LC:2': (5, 51433, 2594, 71028, 71015, 13, 13, 0, 0, 0, 0, 0, 0, 0),
    '3AAA:1': (1, 66801, 2120, 3182, 2927, 1104, 570, 558, 1771, 15, 58, 57, 1, 5),
    '3LAC:1': (2, 34932, 6401, 29815, 29749, 220, 220, 0, 0, 0, 0, 0, 0, 0),
}


def kernels():
    """Configure independent copies of the root-cut and ordered-witness kernels."""
    if PROFILES.keys() != EXPECTED.keys():
        raise ValueError(f'Unexpected terminal profiles: {tuple(PROFILES)}')
    index = defaultdict(list)
    for row in PROFILES.values():
        degrees = tuple(sorted(TYPE_DEGREE[k] for k in row.types))
        index[row.x, row.z, degrees, row.shortage, row.excess].append(row)

    cut = run_module('Order67FourteenHighSevenXSoleVBroad')
    cut.update(X=X, V=V, OTHER=GENERIC, X_MASK=X_MASK, V_MASK=V_MASK,
               PROFILES=PROFILES, INDEX=index, COARSE={key[:3] for key in index})
    zero = run_module('Order67FourteenHighSevenXNoLowerSix')
    zero.update(X=X, X_MASK=X_MASK)
    return SimpleNamespace(**cut), zero['discarded_pairing']


class ForeignCover:
    """Apply the combined exclusive-low lower bound at all unmarked terminals."""

    def _terminal_options(self, mark, b, c, grades, deficits):
        for option in super()._terminal_options(mark, b, c, grades, deficits):
            n, support, retained, _ = option
            if mark not in X and n in RESIDUAL:
                cover = (5 * (n - support.bit_count()) - retained + RESIDUAL[n]
                         + (14 - n) * (support & X_MASK).bit_count())
                if cover < self.foreign_count:
                    continue
            yield option


class AggregateProjection(ForeignCover, Projection):
    def __init__(self, graph, fixed, supports, low_domains, foreign_count):
        super().__init__(graph, fixed, tuple(option.mask for option in supports))
        self.domains = low_domains
        self.foreign_count = foreign_count


class StrongProjection(ForeignCover, PureXProjection):
    def __init__(self, graph, lows, supports, foreign_count):
        if any(option.mask & V_MASK for option in supports):
            raise ValueError('Unexpected residue selecting V')
        super().__init__(graph, lows, supports, single_witness=True)
        # V occurs in no fixed X support, so this cannot change the cached X pairs.
        self.low_pure |= V_MASK
        self.foreign_count = foreign_count


def screen(graph, degrees, supports, stats):
    low_domains = c_domains(degrees, supports, fixed_lows=FIXED_LOWS)
    low_domains[V[0]] = (8,)
    if not all(low_domains):
        stats['labels'] += 1
        return None
    minima = tuple(min(domain) for domain in low_domains)
    delta = sum(8 - minima[v] for row in supports for v in vertices(row.mask))
    v_shortage = sum(2 - (graph[V[0]] & row.mask).bit_count()
                     for row in supports if not row.mask & V_MASK)
    foreign_count = max(16 + delta, 8 + delta + v_shortage)
    if sum(minima) + 4 * foreign_count > 265:
        stats['weighted_lower'] += 1
        return None

    fixed = tuple(domain[0] if len(domain) == 1 else -1 for domain in low_domains)
    projection = AggregateProjection(graph, fixed, supports, low_domains, foreign_count)
    if not projection.optimistic_at(v for v, known in enumerate(fixed) if known >= 0):
        stats['optimistic'] += 1
        return None
    for lows in product(*low_domains):
        outcome, _ = projection.classify(lows, foreign_cover=True)
        if outcome == 'survives':
            stats['baseline_pass'] += 1
            return low_domains, foreign_count
        stats[outcome] += 1
    return None


def check_residue(graph, supports, label_screen, stats):
    low_domains, foreign_count = label_screen
    for lows in product(*low_domains):
        projection = StrongProjection(graph, lows, supports, foreign_count)
        outcome, weight = projection.classify(lows, foreign_cover=True)
        if outcome != 'terminal':
            raise ValueError(('Unexpected strong screen outcome', outcome, weight, graph, supports, lows))
        stats['strong_terminal'] += 1


def run(root, cut, zero_witness, *, trace=False):
    stats = Counter()
    for partial, selecting, outside in cut.root_cuts(root, stats):
        for graph in cut.completions(partial, outside):
            stats['graphs'] += 1
            if trace and stats['graphs'] % 50000 == 0:
                print(json.dumps(dict(root=root, progress=stats)), flush=True)
            degrees = tuple(neighbors.bit_count() for neighbors in graph)
            domains = [(selecting,)]
            for mark in X[1:]:
                options = tuple(option for option in cut.terminal_options(graph, degrees, mark, 6)
                                if cut.compatible(0, selecting, mark, option))
                if not options:
                    stats['no_local'] += 1
                    break
                domains.append(options)
            else:
                for supports in cut.compatible_supports(domains):
                    stats['joint'] += 1
                    label_screen = screen(tuple(graph), degrees, supports, stats)
                    if label_screen is None:
                        continue
                    low_domains, _ = label_screen
                    if any(option.slack for option in supports):
                        compatible = cut.discarded_pairing(graph, supports)
                    else:
                        compatible = zero_witness(graph, supports, tuple(max(d) for d in low_domains))
                    if not compatible:
                        stats['witness_fail'] += 1
                        continue
                    stats['residue'] += 1
                    check_residue(tuple(graph), supports, label_screen, stats)

    if stats != Counter(dict(zip(FIELDS, EXPECTED[root]))):
        raise ValueError((f'Unexpected census at {root}', dict(stats)))
    print(json.dumps(dict(root=root, **stats, survivors=0)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=EXPECTED)
    parser.add_argument('--trace', action='store_true')
    args = parser.parse_args()
    cut, zero_witness = kernels()
    for name in (args.profile,) if args.profile else EXPECTED:
        run(name, cut, zero_witness, trace=args.trace)
