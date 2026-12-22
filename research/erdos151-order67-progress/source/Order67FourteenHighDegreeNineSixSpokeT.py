"""High-only replay for six seven-spoke highs with a (9,6) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat
from Order67FourteenHighDegreeNineSixSpokeLeaves import partitions


HIGHS = tuple(range(14))
MARKS = HIGHS[:6]
# Terminal order, number of selected marks, selected T highs, selected other highs.
RANKS = ((10, 1, 4, 0), (10, 1, 3, 1), (11, 4, 3, 0))
EXPECTED_PROFILES = 16


def profiles():
    for t_count in (6, 7):
        for grade_seven in (False, True):
            yield t_count, grade_seven, None
    yield 8, True, None
    for pairs in (0, 1):
        for attachments in partitions(6 - 2 * pairs, 3):
            yield 8, False, (pairs, attachments)


class TCenterRows(Projection):
    def __init__(self, t_count, grade_seven, normalized):
        self.t_vertices = HIGHS[6:6 + t_count]
        self.outside = HIGHS[6 + t_count:]
        self.isolates = frozenset(MARKS[:int(grade_seven)])
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('T choice', i, x)) for i in self.t_vertices for x in HIGHS}
        self.ranks = {
            (i, rank): self.variables.id(('T rank', i, rank))
            for i in self.t_vertices for rank in RANKS
        }
        self.ninths = {x: self.variables.id(('type (9,5)', x)) for x in self.outside}

        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x in MARKS:
            self.exactly(self.neighbors(x), int(x not in self.isolates))
        for x in self.t_vertices:
            self.exactly(self.neighbors(x), 3)
        for x in self.outside:
            self.at_most(self.neighbors(x), 9)
            self.exactly(self.neighbors(x), 4, self.ninths[x])
        for i in self.t_vertices:
            self.build_t_row(i)
        self.build_overlap()
        if normalized is not None:
            self.fix_attachment_profile(*normalized)

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def build_t_row(self, center):
        row = {x: self.rows[center, x] for x in HIGHS}
        self.exactly([self.ranks[center, rank] for rank in RANKS], 1)
        for x in sorted(self.isolates | {center}):
            self.clause(-row[x])
        for x in HIGHS:
            if x != center:
                self.clause(-self.edge(center, x), row[x])
        for x in self.outside:
            self.clause(-row[x], self.ninths[x])
        for x, y in combinations(HIGHS, 2):
            self.clause(-row[x], -row[y], -self.edge(x, y))

        shortage = []
        for x in HIGHS:
            if x == center:
                continue
            contacts = [
                self.both(('T crossing', center, x, y), row[y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.at_most(contacts, 2)
            # Each omitted mark already costs one shortage. Count only extra units.
            for minimum in range(1, 2 if x in MARKS else 3):
                hit = self.variables.id(('T crossing at least', center, x, minimum))
                self.at_most(contacts, minimum - 1, -hit)
                self.at_most([-contact for contact in contacts], len(contacts) - minimum, hit)
                shortage.append(self.both(('T extra shortage', center, x, minimum), -row[x], -hit))
        for rank in RANKS:
            _, p_count, t_count, outside_count = rank
            guard = self.ranks[center, rank]
            self.exactly([row[x] for x in MARKS], p_count, guard)
            self.exactly([row[x] for x in self.t_vertices], t_count, guard)
            self.exactly([row[x] for x in self.outside], outside_count, guard)
            self.exactly(shortage, int(rank == RANKS[0]), guard)

    def build_overlap(self):
        good_choices = (*MARKS, *self.t_vertices)
        for i, j in combinations(self.t_vertices, 2):
            common = [
                self.both(('common low-good', i, j, x), self.rows[i, x], self.rows[j, x])
                for x in good_choices
            ]
            for source, chooser in ((i, j), (j, i)):
                chosen = self.rows[chooser, source]
                self.at_most(common, 2, chosen)
                for rank in RANKS[:2]:
                    short = self.both(('directed T ten', source, chooser, rank), chosen, self.ranks[source, rank])
                    self.at_most(common, 1, short)

    def fix_attachment_profile(self, pairs, attachments):
        # A maximum XII supplies two independent T that miss every mark.
        x, y = self.t_vertices[:2]
        self.clause(-self.edge(x, y))
        for i in MARKS:
            self.clause(-self.edge(i, x))
            self.clause(-self.edge(i, y))
        for i, j in combinations(MARKS, 2):
            self.clause(self.edge(i, j) if pairs and (i, j) == (0, 1) else -self.edge(i, j))
        start = 2 * pairs
        for hub, count in zip(self.t_vertices[2:], attachments):
            for i in MARKS[start:start + count]:
                self.clause(self.edge(i, hub))
            start += count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    cases = tuple(profiles())
    if len(cases) != EXPECTED_PROFILES:
        raise ValueError(f'Unexpected profile count: {len(cases)}')
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)

    for index, profile in enumerate(cases):
        stem = f'six-spoke-t-{index:02}'
        instance = TCenterRows(*profile)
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
                model = set(solver.get_model())
                edges = [edge for edge, literal in instance.edges.items() if literal in model]
                rows = {
                    i: [x for x in HIGHS if instance.rows[i, x] in model]
                    for i in instance.t_vertices
                }
                raise ValueError(f'{stem} {profile} survived with edges {edges} and rows {rows}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
