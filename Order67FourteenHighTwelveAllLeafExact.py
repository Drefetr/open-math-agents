"""Exclude all fourteen eight-spoke highs with complete terminal flags."""

import argparse

from pysat.solvers import Solver

from Order67FourteenHighTwelveAllLeafSupports import HIGHS
from Order67FourteenHighTwelveFourSupports import NativePairIncidence


EXPECTED_SIZE = (61630, 450376)


def build_model(solver, *, incidence_type=NativePairIncidence):
    # Permute bare pairs and flip their labels so the first mark's mate and
    # the even endpoints of the other pairs form one of its terminals.
    first = (1 << 1) | sum(1 << i for i in range(2, 14, 2))
    model = incidence_type((first,) + (None,) * (len(HIGHS) - 1), solver)
    model.require_all_terminals()
    model.residual_bounds()
    model.require_deficit_capacity(minimum_deficient=6)
    size = model.variables.top, len(model.cnf)
    if size != EXPECTED_SIZE:
        raise ValueError(f'Unexpected all-mark formula size: {size}')
    return model


def build_formula(solver):
    return build_model(solver).cnf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', choices=('gluecard4', 'minicard'), default='gluecard4')
    args = parser.parse_args()
    with Solver(name=args.solver) as solver:
        clauses = build_formula(solver)
        solver.append_formula(clauses)
        clauses.clear()
        print(f'{args.solver}: {EXPECTED_SIZE[0]} variables, {EXPECTED_SIZE[1]} clauses plus cardinality',
              flush=True)
        if solver.solve():
            raise ValueError('An unrestricted fourteen-mark incidence projection survived')
        print(f'{args.solver}: UNSAT with complete terminals and six distinct deficient lows', flush=True)


if __name__ == '__main__':
    main()
