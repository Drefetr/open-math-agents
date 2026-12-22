"""High-only replay for five seven-spoke highs without a (9,6) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat
from Order67FourteenHighDegreeNineSixSpokeLeaves import partitions


HIGHS = tuple(range(14))
MARKS = HIGHS[:5]
OTHERS = HIGHS[5:]
TYPES = ((9, 5), (9, 4), (9, 3), (8, 6))
# Terminal order, number of selected marks, number of selected (8,6) highs.
RANKS = ((10, 1, 0), (10, 0, 1), (11, 4, 0), (11, 3, 1))
EXPECTED_PROFILES = 28


def profiles():
    for pairs in range(len(MARKS) // 2 + 1):
        remaining = len(MARKS) - 2 * pairs
        for grade_sevens in range(remaining + 1):
            for attachments in partitions(remaining - grade_sevens, remaining):
                yield pairs, grade_sevens, attachments


class FiveSpokeRows(Projection):
    def __init__(self, pairs, grade_sevens, attachments):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {(x, y): self.variables.id(('edge', x, y)) for x, y in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('choice', i, x)) for i in MARKS for x in HIGHS}
        self.types = {(x, kind): self.variables.id(('type', x, kind)) for x in OTHERS for kind in TYPES}
        self.ranks = {(i, rank): self.variables.id(('rank', i, rank)) for i in MARKS for rank in RANKS}
        self.reaches = {
            (i, x, kind): self.both(('uses', i, x, kind), self.rows[i, x], self.types[x, kind])
            for i in MARKS for x in OTHERS for kind in TYPES
        }
        matched = {(x, x + 1) for x in range(0, 2 * pairs, 2)}
        self.isolates = frozenset(MARKS[2 * pairs:2 * pairs + grade_sevens])

        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, y in combinations(MARKS, 2):
            self.clause(self.edge(x, y) if (x, y) in matched else -self.edge(x, y))
        for x in MARKS:
            self.exactly(self.neighbors(x), int(x not in self.isolates))
        start = 2 * pairs + grade_sevens
        for x, count in zip(OTHERS, attachments):
            for i in MARKS[start:start + count]:
                self.clause(self.edge(i, x))
            start += count
        for x in OTHERS:
            neighbors = self.neighbors(x)
            self.at_most(neighbors, 9)
            self.at_most([self.types[x, kind] for kind in TYPES], 1)
            for grade, spokes in TYPES:
                self.exactly(neighbors, grade - spokes, self.types[x, (grade, spokes)])
        for i in MARKS:
            self.build_row(i)
        for i, j in combinations(MARKS, 2):
            common = []
            for x in HIGHS:
                hit = self.both(('common', i, j, x), self.rows[i, x], self.rows[j, x])
                if x in OTHERS:
                    # Every chosen outside type except (9,3) is low-good.
                    hit = self.both(('common low-good', i, j, x), hit, -self.types[x, (9, 3)])
                common.append(hit)
            for source, chooser in ((i, j), (j, i)):
                selected = self.rows[chooser, source]
                self.at_most(common, 3, selected)
                for rank in RANKS[:2]:
                    short = self.both(('directed ten', source, chooser, rank), selected, self.ranks[source, rank])
                    self.at_most(common, 2, short)
        free = OTHERS[len(attachments):]
        for x, y in zip(free, free[1:]):
            left = [self.rows[i, x] for i in MARKS] + [self.edge(i, x) for i in MARKS]
            right = [self.rows[i, y] for i in MARKS] + [self.edge(i, y) for i in MARKS]
            self.order_pair(('outside order', x), left, right)

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def build_row(self, center):
        self.exactly([self.ranks[center, rank] for rank in RANKS], 1)
        for x in sorted(self.isolates | {center}):
            self.clause(-self.rows[center, x])
        for x in OTHERS:
            self.clause(-self.rows[center, x], *(self.types[x, kind] for kind in TYPES))
        for u, v in combinations(HIGHS, 2):
            self.clause(-self.rows[center, u], -self.rows[center, v], -self.edge(u, v))
        for x in HIGHS:
            contacts = [
                self.both(('crossing', center, x, y), self.rows[center, y], self.edge(x, y))
                for y in HIGHS if x != y
            ]
            self.at_most(contacts, 0 if x == center else 2)

        # A (9,4) costs one unit above a (9,5), and a (9,3) costs two.
        extra = [self.reaches[center, x, (9, 4)] for x in OTHERS]
        extra.extend(self.reaches[center, x, (9, 3)] for x in OTHERS for _ in range(2))
        for rank in RANKS:
            order, p_count, eighth_count = rank
            guard = self.ranks[center, rank]
            self.exactly([self.rows[center, x] for x in HIGHS], 2 * (order - 8), guard)
            self.exactly([self.rows[center, x] for x in MARKS], p_count, guard)
            self.exactly([self.reaches[center, x, (8, 6)] for x in OTHERS], eighth_count, guard)
            self.at_most(extra, 0 if eighth_count else 2, guard)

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
        stem = f'five-spoke-leaves-{index:02}'
        instance = FiveSpokeRows(*profile)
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
                assigned = [(x, kind) for (x, kind), literal in instance.types.items() if literal in model]
                rows = {
                    i: [x for x in HIGHS if instance.rows[i, x] in model]
                    for i in MARKS
                }
                raise ValueError(f'{stem} {profile} survived with edges {edges}, types {assigned} and rows {rows}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
