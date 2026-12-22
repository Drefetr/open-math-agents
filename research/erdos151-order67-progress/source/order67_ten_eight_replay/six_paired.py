"""Replay the paired branches among six eight-spoke leaves."""

import argparse
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from projection import bits, has_high_family, has_low_cover, known_good, necessary_options, support_parameters
from six_paired_census import four_peer_census, has_three_peer_family, three_peer_cases


SCREEN_COUNTS = {
    (12, 'three_pairs'): (11, 11),
    (12, 'two_pairs'): (31, 31),
    (12, 'double_mates'): (20, 20),
    (13, 'double_mates'): (20, 20),
    (12, 'one_double'): (11, 11),
    (13, 'one_double'): (11, 11),
    (12, 'exceptional'): (384, 16),
    (13, 'exceptional'): (384, 16),
    (12, 'singleton_mates'): (1312, 33),
    (13, 'singleton_mates'): (480, 9),
}
FOUR_PEER_COUNTS = {
    'marked cores': 7323,
    'structural local': 1320,
    'local grade patterns': 63,
    'joint grade patterns': 1,
    'typed': 1,
    'joint': 1,
}
FORMULAS = {
    (12, 'double_mates'): {
        19: (778, 1258, 311536, 713810),
    },
    (12, 'exceptional'): {
        15: (708, 1174, 281618, 645386),
        271: (451, 859, 144610, 322772),
    },
    (12, 'one_double'): {
        0: (377, 683, 101095, 218641),
        1: (377, 693, 104071, 224829),
        2: (377, 703, 106519, 232519),
        3: (381, 719, 113376, 249650),
        4: (377, 713, 107519, 234645),
        5: (377, 723, 111676, 242969),
        6: (381, 739, 123202, 270359),
        7: (377, 743, 121476, 263554),
        8: (381, 759, 132437, 289283),
        9: (830, 1296, 346926, 798876),
        10: (529, 937, 176133, 396930),
    },
    (12, 'singleton_mates'): {
        15: (526, 940, 165568, 371577),
        239: (526, 940, 165568, 371577),
        495: (724, 1102, 231329, 529120),
        703: (730, 1150, 242434, 554795),
        944: (555, 840, 137910, 301729),
        945: (555, 849, 139062, 304033),
        946: (555, 858, 140282, 310425),
        947: (555, 867, 145004, 323939),
        948: (555, 849, 139062, 304033),
        949: (555, 867, 141084, 312093),
        950: (555, 876, 144816, 319529),
        951: (555, 885, 155662, 346513),
        952: (555, 858, 140282, 310425),
        953: (555, 876, 144816, 319529),
        954: (555, 894, 155620, 342395),
        955: (555, 903, 165974, 367749),
        956: (555, 867, 145004, 323939),
        957: (555, 885, 155662, 346513),
        958: (555, 903, 165974, 367749),
        959: (1017, 1431, 389554, 909556),
    },
    (12, 'three_pairs'): {
        0: (216, 474, 46018, 98763),
        1: (164, 371, 32994, 68705),
        2: (164, 378, 33708, 70133),
        3: (164, 385, 34478, 72681),
        4: (164, 392, 36076, 76879),
        5: (164, 392, 35084, 73941),
        6: (164, 399, 36516, 76789),
        7: (164, 406, 39760, 84615),
        8: (164, 413, 40350, 84825),
        9: (164, 420, 43504, 92311),
        10: (1066, 1396, 400970, 941537),
    },
    (12, 'two_pairs'): {
        19: (924, 1284, 293861, 682194),
        20: (532, 766, 125720, 274688),
        21: (532, 774, 126754, 276756),
        22: (532, 782, 127848, 282256),
        23: (532, 790, 131970, 294122),
        24: (532, 790, 128552, 283712),
        25: (532, 798, 131734, 290052),
        26: (532, 806, 141056, 313358),
        27: (532, 814, 140944, 309536),
        28: (532, 822, 149778, 331306),
        29: (973, 1345, 353744, 824011),
        30: (678, 972, 198564, 452610),
    },
    (13, 'double_mates'): {
        19: (778, 1258, 223756, 483874),
    },
    (13, 'exceptional'): {
        15: (708, 1174, 205344, 443972),
        271: (451, 859, 122384, 259272),
    },
    (13, 'one_double'): {
        0: (377, 683, 87751, 182915),
        1: (377, 693, 88917, 185247),
        2: (377, 703, 90119, 187651),
        3: (381, 719, 94165, 197216),
        4: (377, 713, 91033, 189479),
        5: (377, 723, 92255, 191923),
        6: (381, 739, 96334, 201899),
        7: (377, 743, 94472, 196700),
        8: (381, 759, 98724, 206679),
        9: (830, 1296, 249356, 542374),
        10: (529, 937, 144948, 309124),
    },
    (13, 'singleton_mates'): {
        15: (526, 935, 139887, 297120),
        239: (526, 935, 139887, 297120),
    },
}


def cycle(first, n):
    return tuple((v, v + 1) for v in range(first, first + n - 1)) + ((first, first + n - 1),)


def three_pair_cases():
    yield cycle(0, 8), (0,) * 8, 3, 0, (7,) * 8
    for a, b in combinations_with_replacement(range(4, 8), 2):
        yield cycle(0, 4) + cycle(4, 4), (0,) * 8, 3, 0, (7, 7, 7, 7, 7, a, 7, b)


def two_pair_cases():
    for length in (2, 4, 8):
        remaining = 8 - length
        edges = tuple((v, v + 1) for v in range(length - 1))
        if remaining:
            edges += cycle(length, remaining)
        attached = (1, *((0,) * (length - 2)), 1, *((0,) * remaining))
        for other_side in combinations_with_replacement(range(4, 8), remaining // 2):
            labels = (7,) * length + tuple(c for grade in other_side for c in (7, grade))
            yield edges, attached, 2, 0, labels


def one_pair_double_mates():
    for a, b, c in combinations_with_replacement(range(4, 8), 3):
        yield cycle(0, 6), (0, 0, 0, 0, 0, 0, 2, 2), 1, 0, (7, a, 7, b, 7, c, 7, 7)


def one_pair_one_double_regular():
    for length in (3, 7):
        remaining = 7 - length
        edges = tuple((v, v + 1) for v in range(length - 1))
        if remaining:
            edges += cycle(length, remaining)
        attached = (1, *((0,) * (length - 2)), 1, *((0,) * remaining), 2)
        for other_side in combinations_with_replacement(range(4, 8), remaining // 2):
            labels = (7,) * length + tuple(c for grade in other_side for c in (7, grade)) + (7,)
            yield edges, attached, 1, 0, labels


def one_pair_one_double_exceptional():
    for length in (3, 7):
        remaining = 7 - length
        edges = tuple((v, v + 1) for v in range(length - 1))
        if remaining:
            edges += cycle(length, remaining)
        attached = (1, *((0,) * (length - 2)), 1, *((0,) * remaining), 2)
        omitted_generics = (4, 6) if length == 3 else (2, 4)
        omitted = (0, length - 1, *omitted_generics)
        base = [set() for _ in range(8)]
        for v, w in edges:
            base[v].add(w)
            base[w].add(v)
        admissible = tuple((v, w) for v, w in combinations(omitted, 2) if not base[v] & base[w])
        for flags in product((False, True), repeat=len(admissible)):
            extra = tuple(pair for pair, chosen in zip(admissible, flags, strict=True) if chosen)
            adj = [row.copy() for row in base]
            for v, w in extra:
                adj[v].add(w)
                adj[w].add(v)
            if any(adj[v] & adj[w] for v, w in extra) or max(len(adj[v]) for v in (0, length - 1)) > 3:
                continue
            h = tuple(len(row) + marked for row, marked in zip(adj, attached, strict=True))
            domains = tuple(range(max(0, 6 - h[v]), min(7, 9 - h[v]) + 1) for v in omitted_generics)
            for labels in product(*domains):
                c = [7] * 8
                for v in (0, length - 1):
                    c[v] = 9 - h[v]
                for v, low in zip(omitted_generics, labels, strict=True):
                    c[v] = low
                yield tuple(sorted(tuple(sorted(pair)) for pair in edges + extra)), attached, 1, 0, tuple(c)


def both_exceptional(mark, row):
    return mark not in (8, 9) or (row[0] & bits(range(8, 14))).bit_count() == 4


def both_exceptional_joint(case, alpha):
    neigh, c, domains = necessary_options(case, orders=(12,))
    options = {v: tuple(row for row in rows if both_exceptional(v, row)) for v, rows in domains.items()}
    if not all(options.values()):
        return False
    params = tuple(support_parameters(neigh, c, sizes=range(alpha + 1)))
    return has_high_family(options, known_good(neigh, c, params, options, high=False, maximum_order=alpha))


def two_quartet_filter(case):
    _, _, options = necessary_options(case, orders=(12,))
    outside_mask = bits(range(8))
    quartets = sorted({row[0] & outside_mask for row in options[8]})
    if len(quartets) != 2:
        return None
    left, right = bits((8, 10, 12)), bits((9, 11, 13))

    def admits(mark, row):
        return row[0] == ((right | quartets[0]) if left & (1 << mark) else (left | quartets[1]))

    return admits


def collect_coverage(alpha, lane, cases, joint_test):
    kept = {}
    labelled = joint = 0
    for i, case in enumerate(cases):
        labelled += 1
        if joint_test is not None and not joint_test(case, alpha):
            continue
        joint += 1
        if has_low_cover(case, orders=(12,), maximum_order=alpha):
            kept[i] = case
    if (labelled, joint) != SCREEN_COUNTS[alpha, lane] or kept.keys() != FORMULAS[alpha, lane].keys():
        raise ValueError(f'Unexpected screen at independence {alpha}, {lane}: {labelled}, {joint}, {tuple(kept)}')
    print(f'Independence {alpha}, {lane}: {labelled} typed, {joint} joint, cover positions {tuple(kept)}.',
          flush=True)
    return kept


def check_four_peer(covered):
    counts, candidates = four_peer_census()
    if counts != FOUR_PEER_COUNTS or len(candidates) != 1:
        raise ValueError(f'Unexpected four-peer census: {counts}, {candidates}')
    edges, attached, pairs, isolated, c = candidates[0]
    # Read the two four-vertex paths in order from their marked endpoints.
    order = (0, 4, 5, 1, 2, 6, 7, 3)
    old_edges = set(edges)
    moved = tuple((i, j) for i, j in combinations(range(8), 2)
                  if tuple(sorted((order[i], order[j]))) in old_edges)
    relabeled = (moved, tuple(attached[v] for v in order), pairs, isolated, tuple(c[v] for v in order))
    if relabeled != covered[703]:
        raise ValueError(f'The four-peer residue does not match covered position 703: {relabeled}')
    print(f'Four-peer census at independence twelve: {counts}. Its sole residue is covered position 703.',
          flush=True)


def check_counted(alpha, lane, covered, backend):
    from incidence import solve_counted

    for i, case in covered.items():
        restrict = None
        if lane == 'three_pairs':
            restrict = two_quartet_filter(case)
        elif lane == 'exceptional':
            restrict = both_exceptional
        print(f'Independence {alpha}, {lane}, position {i}: {case}.', flush=True)
        size = solve_counted(case, backend, restrict, private=True, orders=(12,), maximum_order=alpha)
        if size != FORMULAS[alpha, lane][i]:
            raise ValueError(f'Unexpected formula at independence {alpha}, {lane}, position {i}: {size}')
        print(f'{backend} UNSAT.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alpha', type=int, choices=(12, 13))
    parser.add_argument('part', nargs='?', choices=('census', 'leaves'), default='leaves')
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    args = parser.parse_args()

    plans = []
    if args.alpha == 12:
        plans.extend((('three_pairs', three_pair_cases(), None),
                      ('two_pairs', two_pair_cases(), None)))
    plans.extend((
        ('double_mates', one_pair_double_mates(), None),
        ('one_double', one_pair_one_double_regular(), None),
        ('exceptional', one_pair_one_double_exceptional(), both_exceptional_joint),
        ('singleton_mates', three_peer_cases(args.alpha), has_three_peer_family),
    ))
    for lane, cases, joint_test in plans:
        covered = collect_coverage(args.alpha, lane, cases, joint_test)
        if args.alpha == 12 and lane == 'singleton_mates':
            check_four_peer(covered)
        if args.part == 'leaves':
            check_counted(args.alpha, lane, covered, args.solver)


if __name__ == '__main__':
    main()
