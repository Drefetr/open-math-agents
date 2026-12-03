"""Refute the remaining incidence profiles for eight (9,7) highs."""

import argparse
from itertools import chain, combinations
from pathlib import Path

from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFiveSevenSpokes import ElevenMarkIncidence, write_lrat
from Order67FourteenHighSixXSevenUsedGradeTen import triangle_free_atlas
from Order67TerminalScreen import vertices


HIGHS = tuple(range(14))
MARKS = HIGHS[:8]
OTHERS = HIGHS[8:]


def strengthen_matching(instance):
    # At a matched geometry, the rank tests certify low goodness for chosen
    # grade-nine vertices of high degree three or four.
    low_good = {x: instance.variables.id(('high degree at most four', x)) for x in OTHERS}
    for x, flag in low_good.items():
        neighbors = [instance.edge(x, y) for y in HIGHS if y != x]
        instance.at_most(neighbors, 4, flag)
        instance.at_most([-v for v in neighbors], len(neighbors) - 5, -flag)
    for i, j in combinations(MARKS, 2):
        common = []
        for x in HIGHS:
            shared = instance.variables.id(('shared', i, j, x))
            if x in OTHERS:
                shared = instance.both(('matching shared low-good', i, j, x), shared, low_good[x])
            common.append(shared)
        for guard in (instance.rows[i, j], instance.rows[j, i]):
            instance.at_most(common, 2, guard)
    for i in MARKS:
        weak = [
            instance.both(('matching weak entrant', i, x), instance.rows[i, x], -low_good[x])
            for x in OTHERS
        ]
        all_good = instance.variables.id(('matching all low-good', i))
        instance.clause(all_good, *weak)
        for flag in weak:
            instance.clause(-all_good, -flag)
        for j in instance.lows:
            hits = [instance.variables.id(('selected low contact', i, j, x)) for x in HIGHS]
            moved = instance.variables.id(('discarded', i, j))
            instance.clause(-moved, *hits)
            exact = instance.both(('matching exact discard', i, j), moved, all_good)
            instance.exactly(hits, 2, exact)
        for x in OTHERS:
            witnesses = [instance.variables.id(('discarded contact', i, j, x)) for j in instance.lows]
            instance.clause(-instance.rows[i, x], instance.edge(i, x), -low_good[x], *witnesses)


def incidence_profiles():
    graphs = tuple(graph for graph in triangle_free_atlas(8) if max(row.bit_count() for row in graph) <= 2)
    if len(graphs) != 35:
        raise ValueError(f'Unexpected marked geometry count: {len(graphs)}')
    for index, graph in enumerate(graphs):
        geometry = tuple((i, j) for i, row in enumerate(graph) for j in vertices(row) if i < j)
        matching = all(row.bit_count() == 1 for row in graph)
        instance = ElevenMarkIncidence(geometry, mark_count=8, reserve=3 if matching else 1)
        if matching:
            strengthen_matching(instance)
        yield f'geometry-{index:02}', instance


class WidthSevenIncidence(ElevenMarkIncidence):
    def swap_count(self, mark):
        return 3 if mark == 0 else 2

    def build_eleven_row(self, i):
        if i != 0:
            super().build_eleven_row(i)
            self.clause(self.rows[i, 0])
            self.at_most([self.rows[i, j] for j in self.marks if j != i], 3)
            return

        # The only twelve has width seven, choosing every other mark.
        self.clause(-self.two_peers[0])
        for x in HIGHS:
            self.clause(self.rows[0, x] if x in self.marks[1:] else -self.rows[0, x])
            contacts = [
                self.both(('crossing', i, x, y), self.rows[i, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.crossings[i, x] = contacts
            if x == 0 or x in self.others:
                self.exactly(contacts, 2)
        for x, y in combinations(self.marks[1:], 2):
            self.clause(-self.edge(x, y))


def width_seven_profile():
    return 'width-seven-00', WidthSevenIncidence(((0, 1), (0, 2)), mark_count=8, reserve=4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    parser.add_argument('--width-seven-only', action='store_true', help='Replay only the single XII profile.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    if args.width_seven_only:
        profiles = (width_seven_profile(),)
    else:
        profiles = chain(incidence_profiles(), (width_seven_profile(),))
    for stem, instance in profiles:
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
                raise ValueError(f'Surviving incidence for eight marks at {stem}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
