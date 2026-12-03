"""Old-low incidence refutation for nine (9,7) highs with eleven terminals."""

import argparse
from pathlib import Path

from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFiveSevenSpokes import ElevenMarkIncidence, write_lrat
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import vertices


def incidence_profiles():
    graphs = tuple(graph for graph in triangle_free_atlas(9) if max(row.bit_count() for row in graph) <= 2)
    if len(graphs) != 51:
        raise ValueError(f'Unexpected marked geometry count: {len(graphs)}')
    for index, graph in enumerate(graphs):
        geometry = tuple((i, j) for i, row in enumerate(graph) for j in vertices(row) if i < j)
        # One exclusive retained low at each mark leaves at most 44 of the 53 lows.
        yield f'geometry-{index:02}', ElevenMarkIncidence(geometry, mark_count=9, reserve=1, low_limit=44)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for stem, instance in incidence_profiles():
        if args.lrat_dir is not None:
            write_lrat(instance, args.lrat_dir, stem, args.cadical)
            print(f'{stem}: wrote LRAT certificate', flush=True)
            continue
        with Solver(name=args.solver) as solver:
            if args.solver == 'cadical195':
                solver.append_formula(instance.cnf_clauses())
            else:
                instance.append_native(solver)
            if solver.solve():
                raise ValueError(f'Surviving incidence for nine marks at {stem}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
