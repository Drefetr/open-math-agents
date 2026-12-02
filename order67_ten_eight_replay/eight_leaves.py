"""Replay eight eight-spoke highs with at least one leaf at independence thirteen."""

import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from projection import (
    H, bits, compositions, has_high_family, has_low_cover, known_good,
    leaf_census, members, necessary_options, support_parameters,
)


MARK_COUNT = 8
OUTSIDE = range(len(H) - MARK_COUNT)
CENSUS = {'shapes': 47641, 'optimistic': 275, 'labels': 1031232, 'survivors': 1187}
FORMULAS = {
    23: (434, 1229, 171024, 367932),
    58: (475, 758, 135260, 291501),
    59: (475, 766, 137910, 296777),
    60: (895, 1218, 329197, 730703),
    74: (530, 2531, 347731, 731271),
    76: (530, 2657, 374967, 792368),
    111: (432, 935, 155503, 335410),
    112: (500, 1019, 179882, 391386),
    142: (510, 762, 140489, 304816),
    146: (392, 843, 130770, 281313),
    172: (360, 780, 111969, 240495),
    396: (465, 2976, 453231, 956899),
    697: (900, 1157, 358075, 800975),
    739: (505, 3258, 499465, 1053855),
    741: (582, 3853, 671788, 1436059),
    777: (597, 773, 180308, 393274),
    778: (597, 777, 180980, 394618),
    779: (597, 781, 181664, 395986),
    780: (597, 789, 193500, 424822),
    781: (597, 785, 182004, 396666),
    782: (597, 789, 182696, 398050),
    783: (597, 797, 194556, 428098),
    784: (597, 797, 183764, 401350),
    785: (597, 805, 196156, 431290),
    786: (1086, 1324, 495490, 1120803),
    804: (412, 1563, 282188, 606625),
    832: (803, 1015, 324761, 724959),
    872: (325, 985, 157400, 339160),
    956: (303, 855, 112532, 240586),
    957: (843, 1086, 335556, 749816),
    987: (413, 886, 133339, 289210),
    1007: (801, 1013, 311062, 692860),
    1011: (308, 753, 108988, 235759),
    1054: (397, 984, 133195, 286018),
    1056: (883, 1163, 335724, 751047),
}


def leaf_shapes():
    for neighbors in triangle_free_atlas(len(OUTSIDE)):
        automorphisms = tuple(
            order for order in permutations(OUTSIDE)
            if all(bits(order[w] for w in members(neighbors[v])) == neighbors[order[v]]
                   for v in OUTSIDE)
        )
        adjacency = tuple(set(members(row)) for row in neighbors)
        for pairs in range(MARK_COUNT // 2 + 1):
            for total in range(MARK_COUNT - 2 * pairs + 1):
                if total == pairs == 0:
                    continue
                for attached in compositions(total, len(OUTSIDE)):
                    if any(len(row) + leaves > 9 for row, leaves in zip(adjacency, attached, strict=True)):
                        continue
                    if any(tuple(attached[v] for v in order) < attached for order in automorphisms):
                        continue
                    yield adjacency, attached, pairs, MARK_COUNT - 2 * pairs - total


def check_leaf_census():
    census, residues = leaf_census(leaf_shapes())
    isolate_counts = Counter(residue[3] for residue in residues)
    if census != CENSUS or isolate_counts != {0: 1036, 1: 27}:
        raise ValueError(f'Unexpected eight-mark leaf census: {census}, isolate counts {dict(isolate_counts)}')
    print(f'Leaf census: {census}, {len(residues)} typed residues.', flush=True)

    joint = {}
    for i, residue in enumerate(residues):
        neighbors, low_counts, domains = necessary_options(residue)
        parameters = tuple(support_parameters(neighbors, low_counts))
        low_good = known_good(neighbors, low_counts, parameters, domains, high=False)
        if has_high_family(domains, low_good):
            joint[i] = residue

    remaining = {i: residue for i, residue in joint.items() if has_low_cover(residue)}
    if len(joint) != 128 or remaining.keys() != FORMULAS.keys() or any(r[3] for r in remaining.values()):
        raise ValueError(f'Unexpected leaf overlap/coverage counts: {len(joint)}, {tuple(remaining)}')
    print(f'Leaf census retained {len(joint)} joint families and {len(remaining)} pure-leaf coverage residues.',
          flush=True)
    return remaining


def check_leaves(cases, backend):
    from incidence import solve_counted

    for i, residue in cases.items():
        print(f'Leaf case {i}: {residue}', flush=True)
        dimensions = solve_counted(residue, backend, private=True)
        if dimensions != FORMULAS[i]:
            raise ValueError(f'Unexpected formula dimensions for leaf case {i}: {dimensions}')
        print(f'{backend} UNSAT for leaf case {i}.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part', nargs='?', choices=('census', 'leaves'), default='leaves')
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    args = parser.parse_args()
    cases = check_leaf_census()
    if args.part == 'leaves':
        check_leaves(cases, args.solver)


if __name__ == '__main__':
    main()
