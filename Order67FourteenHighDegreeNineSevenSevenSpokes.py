"""Old-low incidence refutation for seven (9,7) highs with eleven terminals."""

import argparse
from pathlib import Path

from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFiveSevenSpokes import ElevenMarkIncidence, write_lrat
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import vertices


MARKS = tuple(range(7))


def marked_geometries():
    for graph in triangle_free_atlas(len(MARKS)):
        if max(row.bit_count() for row in graph) <= 2:
            yield tuple((i, j) for i, row in enumerate(graph) for j in vertices(row) if i < j)


def incidence_profiles():
    geometries = tuple(marked_geometries())
    if len(geometries) != 22:
        raise ValueError(f'Unexpected marked geometry count: {len(geometries)}')
    for index, geometry in enumerate(geometries):
        instance = ElevenMarkIncidence(geometry, mark_count=len(MARKS), reserve=2)
        for i in MARKS:
            instance.at_most([instance.rows[i, j] for j in MARKS if j != i], 5)
        yield f'geometry-{index:02}', instance

    # A source choosing six peers has both old highs among those peers,
    # which are independent. All marked edges then meet that source.
    instance = ElevenMarkIncidence(((0, 1), (0, 2)), mark_count=len(MARKS), reserve=1)
    for peer in MARKS[1:]:
        instance.clause(instance.rows[0, peer])
    yield 'six-peer-00', instance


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
                raise ValueError(f'Surviving old-low incidence for seven marks at {stem}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
