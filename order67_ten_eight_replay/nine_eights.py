"""Replay the nine-eight-spoke case at ordinary independence thirteen."""

import argparse
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from projection import (
    bits, compositions, has_high_family, has_low_cover, known_good, leaf_census,
    members, necessary_options, support_parameters,
)


MARKS = tuple(range(5, 14))
MARK_MASK = bits(MARKS)
OUTSIDE = range(5)
BIPARTITE = tuple((v, w) for v in range(3) for w in (3, 4))
CYCLE = ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))
FULL_BIPARTITE = BIPARTITE, (0,) * 5, 0, 9, (7, 7, 7, 6, 6)
SMALL_PAIR = bits((3, 4))
BIG_PAIRS = (0b110, 0b101, 0b011)
LANES = (
    (1, ((0, 0, 0), (1, 1, 1), (2, 2))),
    (2, ((0, 0, 0), (1, 1, 1), (2,))),
    (2, ((0, 0, 0), (1, 1), (2, 2))),
    (3, ((0, 0, 0), (1, 1), (2,))),
    (3, ((0, 0), (1, 1), (2, 2))),
    (3, ((0, 0, 0), (1, 1, 1))),
    (3, ((0, 0, 1), (2, 2, 2))),
)
ISOLATE_FORMULAS = (
    (47077, 102798),
    (32898, 71038),
    (46411, 100644),
    (24571, 52668),
    (50908, 112273),
    (21717, 46322),
    (18837, 39770),
)
LEAF_FORMULAS = {
    12: (136788, 299032),
    13: (208208, 455002),
    34: (401929, 874717),
    40: (220683, 489617),
    52: (232923, 511268),
    111: (168899, 370385),
    129: (324569, 719676),
    161: (166969, 366858),
}
PRIVATE_FORMULAS = {
    53: (606786, 1350194),
    66: (194166, 432923),
    69: (216672, 476567),
    70: (339651, 759452),
    133: (208967, 462187),
}


def leaf_shapes():
    for neigh in triangle_free_atlas(len(OUTSIDE)):
        group = tuple(order for order in permutations(OUTSIDE)
                      if all(bits(order[w] for w in members(neigh[v])) == neigh[order[v]]
                             for v in OUTSIDE))
        adj = tuple(set(members(row)) for row in neigh)
        for pairs in range(5):
            for total in range(10 - 2 * pairs):
                if total == pairs == 0:
                    continue
                for external in compositions(total, len(OUTSIDE)):
                    if any(len(row) + cells > 9 for row, cells in zip(adj, external)):
                        continue
                    if any(tuple(external[v] for v in order) < external for order in group):
                        continue
                    yield adj, external, pairs, 9 - 2 * pairs - total


def check_leaf_census():
    census, residues = leaf_census(leaf_shapes())
    expected = {'shapes': 13581, 'optimistic': 107, 'labels': 101184, 'survivors': 291}
    if census != expected or len(residues) != 276:
        raise ValueError(f'Unexpected nine-mark leaf census: {census}, {len(residues)} residues')
    joint = {}
    for i, residue in enumerate(residues):
        neigh, c, domains = necessary_options(residue)
        parameters = tuple(support_parameters(neigh, c))
        if has_high_family(domains, known_good(neigh, c, parameters, domains, high=False)):
            joint[i] = residue
    remaining = {i: residue for i, residue in joint.items() if has_low_cover(residue)}
    if len(joint) != 41 or remaining.keys() != LEAF_FORMULAS.keys() | PRIVATE_FORMULAS.keys():
        raise ValueError(f'Unexpected leaf overlap/coverage counts: {len(joint)}, {tuple(remaining)}')
    print(f'Leaf census retained {len(joint)} joint families and {len(remaining)} coverage residues.', flush=True)
    return remaining


def check_leaves(cases, backend):
    from incidence import solve_counted

    for i, residue in cases.items():
        private = i in PRIVATE_FORMULAS
        expected = PRIVATE_FORMULAS[i] if private else LEAF_FORMULAS[i]
        print(f'Leaf case {i}: {residue}', flush=True)
        result = solve_counted(residue, backend, private=private)
        if result[2:] != expected:
            raise ValueError(f'Unexpected formula size for leaf case {i}: {result[2:]}')
        print(f'{backend} UNSAT', flush=True)


def outside_labels():
    for values in combinations_with_replacement(range(3, 7), 2):
        yield BIPARTITE, (0,) * 5, 0, 9, (7, 7, 7, *values)
    for value in range(4, 8):
        yield CYCLE, (0,) * 5, 0, 9, (value, 7, 7, 7, 7)


def lane_filter(small_count, classes):
    small_marks = MARKS[:small_count]
    small = bits(small_marks)
    big = MARK_MASK ^ small
    rules = {v: (SMALL_PAIR, small, 0) for v in small_marks}
    index = small_count
    for group in classes:
        vertices = MARKS[index:index + len(group)]
        own = bits(vertices)
        for v, pair in zip(vertices, group, strict=True):
            rules[v] = (BIG_PAIRS[pair], own, big ^ own)
        index += len(group)
    if index != len(MARKS):
        raise ValueError(f'The lane does not assign every mark: {small_count}, {classes}')

    def admits(mark, choice):
        support = choice[0]
        pair, forbidden, mandatory = rules[mark]
        return support & ~MARK_MASK == pair and not support & forbidden and support & mandatory == mandatory

    return admits


def check_isolate_census():
    survivors = []
    for i, residue in enumerate(outside_labels()):
        if has_low_cover(residue, orders=(12,)):
            survivors.append(i)
    if survivors != list(range(10)):
        raise ValueError(f'Unexpected outside labels after low coverage: {survivors}')
    print('All four cycle labels are excluded by common-low coverage.', flush=True)


def check_lanes(backend):
    from incidence import solve_counted

    for i, ((small, classes), expected) in enumerate(zip(LANES, ISOLATE_FORMULAS, strict=True)):
        print(f'Bipartite lane {i} with {small} small-side marks and classes {classes}', flush=True)
        result = solve_counted(FULL_BIPARTITE, backend, lane_filter(small, classes), orders=(12,))
        if result[2:] != expected:
            raise ValueError(f'Unexpected formula size for lane {i}: {result[2:]}')
        print(f'{backend} UNSAT', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part', nargs='?', choices=('all', 'census', 'leaves', 'isolates'), default='all')
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    args = parser.parse_args()
    if args.part in ('all', 'census', 'leaves'):
        leaves = check_leaf_census()
        if args.part != 'census':
            check_leaves(leaves, args.solver)
    if args.part in ('all', 'census', 'isolates'):
        check_isolate_census()
        if args.part != 'census':
            check_lanes(args.solver)


if __name__ == '__main__':
    main()
