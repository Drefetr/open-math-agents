"""Replay the six eight-spoke leaves whose mates are all outside the six."""

import argparse
from ast import literal_eval
from itertools import combinations
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from projection import (
    H, bits, has_low_cover, known_good, maximum_options, members, necessary_options, support_parameters,
)
from six_attached_geometry import VM, WM, atlas_audit, from_cuts, typed_census


CENSUS_FIELDS = (
    'mark joint bases', 'max structurally possible', 'grade patterns', 'individual grade patterns',
    'differential maximum checks', 'joint grade patterns', 'typed', 'initial joint', 'exact joint',
)
CENSUS = {
    (12, 0): (51, 51, 192, 51, 51, 14, 14, 14, 14),
    (12, 1): (85, 85, 606, 147, 85, 58, 107, 107, 107),
    (12, 2): (116, 116, 1503, 421, 116, 30, 62, 62, 58),
    (12, 3): (33, 33, 640, 212, 33, 9, 22, 22, 22),
    (13, 0): (51, 12, 44, 12, 12, 4, 4, 4, 4),
    (13, 1): (85, 85, 606, 147, 85, 26, 43, 30, 29),
    (13, 2): (116, 116, 1503, 421, 116, 18, 38, 34, 30),
    (13, 3): (33, 33, 640, 212, 33, 30, 184, 184, 20),
}
STRUCTURAL = (
    (31, 4797, 193, 51), (57, 23596, 169, 85), (28, 24057, 215, 116), (0, 2888, 33, 33),
)
TWO_PAIR_CASES = {
    3: {(4, 7), (5, 6)},
    6: {(3, 4), (6, 7)},
    19: {(4, 7), (5, 6)},
}
ALL_NINE_BICLIQUE = 16
ANALYTIC_CASES = TWO_PAIR_CASES.keys() | {ALL_NINE_BICLIQUE}
FORMULAS = {
    (12, 0): {
        1: (774, 1242, 263472, 605475),
        4: (545, 1036, 178131, 399626),
        13: (263, 793, 86137, 182410),
    },
    (12, 1): {
        37: (124, 417, 35454, 72896),
        38: (124, 421, 37032, 76112),
        49: (550, 1041, 187296, 421273),
        87: (605, 1126, 214676, 484147),
    },
    (12, 2): {
        28: (381, 764, 110703, 239407),
        29: (381, 776, 114874, 248105),
        30: (381, 788, 118212, 258157),
        31: (381, 800, 119499, 260925),
        32: (381, 812, 124907, 271765),
        33: (381, 836, 137207, 297585),
        34: (401, 822, 130829, 288604),
        35: (401, 846, 143882, 316140),
        36: (401, 870, 156312, 341650),
        37: (876, 1425, 389543, 896792),
        44: (691, 1236, 260808, 591559),
    },
    (12, 3): {},
    (13, 0): {
        0: (545, 1036, 145273, 307464),
        3: (263, 793, 78682, 160041),
    },
    (13, 1): {
        1: (159, 619, 53768, 108572),
        5: (168, 687, 61848, 125719),
        10: (550, 1041, 149009, 316023),
        12: (275, 1136, 113553, 232993),
        14: (194, 910, 89179, 182316),
        22: (186, 833, 76663, 155107),
        25: (605, 1126, 162545, 344806),
        28: (182, 806, 73946, 149177),
    },
    (13, 2): {
        4: (320, 1283, 135683, 279739),
        6: (244, 1085, 108359, 221935),
        8: (381, 764, 91804, 190044),
        9: (381, 776, 93190, 192816),
        10: (381, 788, 94620, 195676),
        11: (381, 800, 95744, 197924),
        12: (381, 812, 97198, 200832),
        13: (381, 836, 99874, 206726),
        14: (401, 822, 102106, 212535),
        15: (401, 846, 104736, 218373),
        16: (401, 870, 107702, 224307),
        17: (876, 1425, 254213, 550716),
        22: (691, 1236, 182394, 387839),
    },
    (13, 3): {
        0: (539, 3053, 358981, 741654),
        1: (577, 3321, 391521, 805632),
        2: (420, 2524, 275173, 560338),
        4: (291, 1345, 132994, 270293),
        7: (226, 670, 65180, 133369),
        8: (226, 678, 65958, 134925),
        9: (226, 686, 66764, 136537),
        10: (226, 694, 67464, 137937),
        11: (226, 702, 68286, 139581),
        12: (226, 718, 69870, 142804),
        13: (226, 694, 67598, 138205),
        14: (226, 710, 69138, 141340),
        15: (226, 726, 70767, 144596),
        17: (632, 3671, 434471, 890467),
        18: (467, 2822, 307833, 623125),
    },
}


def check_structural(doubles):
    direct = from_cuts(doubles)
    alternate, counts = atlas_audit(doubles)
    actual = (len(direct), counts['colored bases'], counts['some XII at every leaf'], counts['mark-only joint'])
    if direct != alternate or actual != STRUCTURAL[doubles] or actual[-1] != counts['mark-only joint wide']:
        raise ValueError(f'Unexpected structural audit at {doubles} double mates: {counts}')
    print(f'Double mates {doubles}, structural audit: {counts}. Narrow keys identical.', flush=True)


def three_double_good(neigh, c, marks):
    if len(marks) != 6 or any(neigh[v].bit_count() != 1 for v in marks):
        raise ValueError('Expected six attached leaves.')
    mates = bits({next(members(neigh[v])) for v in marks})
    if mates.bit_count() != 3 or mates & VM or any(
        (neigh[w] & VM).bit_count() != 2 for w in members(mates)
    ):
        raise ValueError('Expected three double mate groups.')
    additional = bits(v for v, row in enumerate(neigh) if row.bit_count() == 3 and c[v] == 6)
    return mates, additional


def check_two_pairs(position, case):
    neigh, c, domains = necessary_options(case, orders=(12,))
    mates, additional = three_double_good(neigh, c, domains)
    low_good = additional | bits(v for v, row in enumerate(neigh) if row.bit_count() == 2 and c[v] == 7)
    pairs = set()
    for v, rows in domains.items():
        mate, = members(neigh[v])
        external = VM & ~neigh[mate]
        for support, n, r, allowance, common in rows:
            outside = support & WM & ~mates
            if (n, r, allowance, common) != (12, 5, 0, 3) or support & VM != external or (
                outside.bit_count() != 2 or outside & ~low_good
            ):
                raise ValueError(f'Unexpected marked support in the two-choice exclusion: {case}')
            pairs.add(tuple(members(outside)))
    if pairs != TWO_PAIR_CASES[position]:
        raise ValueError(f'Unexpected outside pairs at position {position}: {pairs}')
    # Any two different mate groups using the same pair share four low-good choices.
    print(f'Two outside pairs {tuple(sorted(pairs))} cannot serve three groups.', flush=True)


def check_all_nine_biclique(case):
    from incidence import can_append_target

    a, b = (3, 4, 5), (6, 7)
    expected = (tuple((u, v) for u in a for v in b), (2, 2, 2, 0, 0, 0, 0, 0), 0, 0,
                (7, 7, 7, 7, 7, 7, 6, 6))
    if case != expected:
        raise ValueError(f'Unexpected all-nine biclique: {case}')
    neigh, c, domains = necessary_options(case, orders=(12,))
    mates, additional = three_double_good(neigh, c, domains)
    if any(neigh[v].bit_count() + c[v] != 9 for v in H) or additional != bits(b):
        raise ValueError('The biclique low-good certification failed.')
    pairs = (*tuple(combinations(a, 2)), b)
    for v, rows in domains.items():
        mate, = members(neigh[v])
        base = (VM & ~neigh[mate]) | neigh[v]
        marked = {(base | bits(pair), 12, 5, 0, 3) for pair in pairs}
        if set(rows) != marked:
            raise ValueError(f'Unexpected all-nine biclique marked supports at {v}: {rows}')
    parameters = tuple(support_parameters(neigh, c, sizes=range(14)))
    high_good = known_good(neigh, c, parameters, domains, high=True)
    if VM & ~high_good:
        raise ValueError('A biclique mark could have an extra high neighbor.')
    for u, v in combinations(members(WM), 2):
        if bits((u, v)) & high_good or neigh[u] & ((1 << v) | neigh[v]):
            continue
        if (can_append_target(parameters, neigh, c, u, v) and
            can_append_target(parameters, neigh, c, v, u)):
            raise ValueError(f'Unexpected possible nonbare high pair {(u, v)} in the biclique.')
    all_a = bits(a)
    maxima = {(VM | bits(pair), 2) for pair in pairs}
    maxima.add((VM | all_a, 4))
    maxima.update(((VM & ~(1 << v)) | all_a, 0) for v in domains)
    maxima.update(((VM & ~neigh[w]) | (1 << w) | all_a, 0) for w in members(mates))
    if set(maximum_options(parameters, 13)) != maxima:
        raise ValueError('Unexpected projected maximum supports in the biclique.')
    print('All-nine biclique matches the analytic exclusion, with no possible extra high pair.', flush=True)


def solve_case(alpha, doubles, position, case, backend):
    from incidence import solve_counted

    size = solve_counted(case, backend, private=True, orders=(12,), maximum_order=alpha)
    if size != FORMULAS[alpha, doubles][position]:
        raise ValueError(f'Unexpected formula at {alpha}, {doubles}, {position}: {size}')
    print(f'{backend} UNSAT.', flush=True)


def check_cases(alpha, doubles, mode, backend):
    counts, residues = typed_census(alpha, doubles)
    actual = tuple(counts.get(field, 0) for field in CENSUS_FIELDS)
    if actual != CENSUS[alpha, doubles] or len(residues) != actual[-1]:
        raise ValueError(f'Unexpected typed census at {alpha}, {doubles}: {counts}')
    print(f'Independence {alpha}, double mates {doubles}, typed census: {counts}.', flush=True)
    if mode == 'census':
        return
    covered = {i: case for i, case in enumerate(residues) if has_low_cover(case, orders=(12,), maximum_order=alpha)}
    analytic = ANALYTIC_CASES if (alpha, doubles) == (13, 3) else set()
    expected = FORMULAS[alpha, doubles].keys() | analytic
    if covered.keys() != expected:
        raise ValueError(f'Unexpected common-low cover positions at {alpha}, {doubles}: {tuple(covered)}')
    print(f'Independence {alpha}, double mates {doubles}, covered positions {tuple(covered)}.', flush=True)
    if mode == 'cover':
        return
    for position, case in covered.items():
        print(f'Independence {alpha}, double mates {doubles}, position {position}: {case}.', flush=True)
        if position in analytic:
            if position == ALL_NINE_BICLIQUE:
                check_all_nine_biclique(case)
            else:
                check_two_pairs(position, case)
        elif backend == 'glucose42':
            # A new solver process avoids native Glucose faults seen after multiple formulas on Windows.
            command = [sys.executable, '-B', str(Path(__file__).resolve()), str(alpha), '--solver', backend,
                       '--worker', str(doubles), str(position)]
            child = subprocess.run(command, input=repr(case), text=True, capture_output=True)
            if child.returncode:
                raise RuntimeError(f'{backend} worker failed at {alpha}, {doubles}, {position} '
                                   f'with exit status {child.returncode}.\n{child.stdout}{child.stderr}')
            print(child.stdout, end='', flush=True)
        else:
            solve_case(alpha, doubles, position, case, backend)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alpha', type=int, choices=(12, 13))
    parser.add_argument('mode', nargs='?', choices=('census', 'cover', 'leaves'), default='leaves')
    parser.add_argument('--doubles', type=int, choices=range(4))
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    parser.add_argument('--audit-cuts', action='store_true')
    parser.add_argument('--worker', type=int, nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker is not None:
        doubles, position = args.worker
        solve_case(args.alpha, doubles, position, literal_eval(sys.stdin.read()), args.solver)
        return
    for doubles in range(4) if args.doubles is None else (args.doubles,):
        if args.audit_cuts:
            check_structural(doubles)
        check_cases(args.alpha, doubles, args.mode, args.solver)


if __name__ == '__main__':
    main()
