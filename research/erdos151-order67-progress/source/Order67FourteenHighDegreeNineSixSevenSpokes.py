"""Old-low incidence refutation for six (9,7) highs with eleven terminals."""

import argparse
from pathlib import Path

from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFiveSevenSpokes import ElevenMarkIncidence, write_lrat
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import vertices


def geometries():
    for graph in triangle_free_atlas(6):
        degrees = tuple(row.bit_count() for row in graph)
        # The manuscript closes the marked six-cycle separately. Every
        # other allowed geometry has a vertex of degree less than two.
        if max(degrees) <= 2 and min(degrees) < 2:
            yield tuple((i, j) for i, row in enumerate(graph) for j in vertices(row) if i < j)


def pairings(items):
    if not items:
        yield ()
        return
    first, *rest = items
    for second in rest:
        for tail in pairings([x for x in rest if x != second]):
            yield ((first, second), *tail)


def paired_hub_graphs():
    """Label the analytically excluded shape in the replay's column order."""
    for pairing in pairings(list(range(6))):
        # The two hubs have zero membership and zero mark adjacency. Each
        # remaining high is chosen precisely in the rows of its two R neighbors.
        groups = sorted(pairing, key=lambda pair: tuple(x in pair for x in range(6)))
        graph = set()
        for index, pair in enumerate(groups):
            for x in (8 + 2 * index, 9 + 2 * index):
                graph.update((r, x) for r in pair)
                graph.update((h, x) for h in (6, 7))
        yield graph


def six_mark_incidence(geometry):
    instance = ElevenMarkIncidence(geometry, mark_count=6, reserve=2)
    if not geometry:
        for graph in paired_hub_graphs():
            instance.clause(*(var if edge not in graph else -var for edge, var in instance.edges.items()))
    return instance


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    cases = tuple(geometries())
    if len(cases) != 14:
        raise ValueError(f'Unexpected marked geometry count: {len(cases)}')
    for index, geometry in enumerate(cases):
        instance = six_mark_incidence(geometry)
        stem = f'geometry-{index:02}'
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
                raise ValueError(f'Surviving old-low incidence for six marks with geometry {geometry}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
