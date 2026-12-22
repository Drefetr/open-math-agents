"""Replay the fourteen-high, bare-degree-nine, ten-eight-spoke exclusion."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from projection import ISOLATE_LANES, isolate_case, isolate_filters, leaf_cases


PURE_FORMULAS = {27: (414036, 1334349), 44: (383331, 1240652)}
COUNTED_FORMULAS = {
    12: (797088, 1822254),
    26: (301528, 674456),
    48: (350068, 791104),
    57: (225726, 506935),
}
ISOLATE_FORMULAS = (
    (171, 290, 54792, 120287),
    (322, 444, 109064, 240828),
    (277, 404, 106634, 234695),
    (228, 347, 100645, 222202),
    (162, 281, 54768, 118598),
    (164, 284, 45305, 98362),
)


def check_size(actual, expected):
    if actual != expected:
        raise ValueError(f'Expected formula size {expected}, found {actual}')


def check_leaves(cases, backend):
    from incidence import solve_counted, solve_pure

    for case, residue in cases.items():
        print(f'Leaf case {case}: {residue}', flush=True)
        if case in PURE_FORMULAS:
            check_size(solve_pure(residue, backend), PURE_FORMULAS[case])
        else:
            check_size(solve_counted(residue, backend, private=True)[2:], COUNTED_FORMULAS[case])
        print(f'{backend} UNSAT', flush=True)


def check_isolates(residue, backend):
    from incidence import solve_counted

    for lane, expected in zip(ISOLATE_LANES, ISOLATE_FORMULAS, strict=True):
        print(f'Isolate lane {lane}', flush=True)
        check_size(solve_counted(residue, backend, *isolate_filters(*lane)), expected)
        print(f'{backend} UNSAT', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part', nargs='?', choices=('all', 'census', 'leaves', 'isolates'), default='all')
    parser.add_argument('--solver', choices=('cadical195', 'glucose42'), default='cadical195')
    args = parser.parse_args()

    if args.part in ('all', 'census', 'leaves'):
        leaves = leaf_cases()
        print(f'Leaf cases after the projection checks: {tuple(leaves)}', flush=True)
        if args.part != 'census':
            check_leaves(leaves, args.solver)
    if args.part in ('all', 'census', 'isolates'):
        isolates = isolate_case()
        print(f'Isolate case after the projection checks: {isolates}', flush=True)
        if args.part != 'census':
            check_isolates(isolates, args.solver)


if __name__ == '__main__':
    main()
