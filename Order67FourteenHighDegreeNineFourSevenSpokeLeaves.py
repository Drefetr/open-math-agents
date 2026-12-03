"""High-only replay for four seven-spoke highs without a (9,6) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
MARKS = HIGHS[:4]
OTHERS = HIGHS[4:]
ATTACHMENTS = ((1, 1, 1, 1), (2, 1, 1), (2, 2))
TYPES = ((9, 5), (9, 4), (9, 3), (9, 2), (8, 6), (8, 5))
UNCERTIFIED = ((9, 3), (9, 2), (8, 5))
# Order, selected marks, outside eighth type, extra ninth deficit budget,
# and whether the row can spend one extra unit of high excess.
RANKS = (
    (10, 1, None, 3, False),
    (10, 0, (8, 6), 1, False),
    (10, 0, (8, 5), 0, False),
    (10, 0, None, 0, True),
    (11, 3, (8, 6), 1, False),
    (11, 3, (8, 5), 0, False),
    (11, 3, None, 0, True),
)


class FourSpokeLeaves(Projection):
    def __init__(self, attachments):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('choice', i, x)) for i in MARKS for x in HIGHS}
        self.types = {(x, kind): self.variables.id(('type', x, kind)) for x in OTHERS for kind in TYPES}
        self.ranks = {(i, rank): self.variables.id(('rank', i, rank)) for i in MARKS for rank in RANKS}
        self.reaches = {
            (i, x, kind): self.both(('uses', i, x, kind), self.rows[i, x], self.types[x, kind])
            for i in MARKS for x in OTHERS for kind in TYPES
        }
        self.elevens = {i: self.variables.id(('eleven', i)) for i in MARKS}
        self.twelve = {x: self.variables.id(('maximum twelve', x)) for x in OTHERS}

        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x in MARKS:
            self.exactly(self.neighbors(x), 1)
        start = 0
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
                    for kind in UNCERTIFIED:
                        hit = self.both(('common excludes', i, j, x, kind), hit, -self.types[x, kind])
                common.append(hit)
            for source, chooser in ((i, j), (j, i)):
                selected = self.rows[chooser, source]
                self.at_most(common, 3, selected)
                short = self.both(('directed ten', source, chooser), selected, -self.elevens[source])
                self.at_most(common, 2, short)

        self.build_maximum_twelve()
        free = OTHERS[len(attachments):]
        for x, y in zip(free, free[1:]):
            left = [self.rows[i, x] for i in MARKS] + [self.edge(i, x) for i in MARKS] + [self.twelve[x]]
            right = [self.rows[i, y] for i in MARKS] + [self.edge(i, y) for i in MARKS] + [self.twelve[y]]
            self.order_pair(('outside order', x), left, right)

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def build_row(self, center):
        self.exactly([self.ranks[center, rank] for rank in RANKS], 1)
        self.clause(-self.rows[center, center])
        for x in OTHERS:
            self.clause(-self.rows[center, x], *(self.types[x, kind] for kind in TYPES))
        for u, v in combinations(HIGHS, 2):
            self.clause(-self.rows[center, u], -self.rows[center, v], -self.edge(u, v))

        slack = self.variables.id(('extra high excess', center))
        for rank in RANKS:
            self.clause(-self.ranks[center, rank], slack if rank[-1] else -slack)
            self.clause(-self.ranks[center, rank],
                        self.elevens[center] if rank[0] == 11 else -self.elevens[center])
        used_allowance = []
        for x in HIGHS:
            contacts = [
                self.both(('crossing', center, x, y), self.rows[center, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            limit = 0 if x == center else 2
            paid = self.variables.id(('uses excess allowance', center, x))
            self.at_most(contacts, limit + 1)
            self.at_most(contacts, limit, -paid)
            self.at_most([-contact for contact in contacts], len(contacts) - limit - 1, paid)
            used_allowance.append(paid)
            if x != center:
                lower = 1 if x in MARKS else 2
                omitted = self.both(('omitted in raw-slack rank', center, x), slack, -self.rows[center, x])
                self.at_most([-contact for contact in contacts], len(contacts) - lower, omitted)
        self.exactly(used_allowance, 1, slack)
        self.exactly(used_allowance, 0, -slack)

        extra = [
            self.reaches[center, x, (9, spokes)]
            for x in OTHERS for spokes in (4, 3, 2) for _ in range(5 - spokes)
        ]
        for rank in RANKS:
            order, p_count, eighth, cap, _ = rank
            guard = self.ranks[center, rank]
            self.exactly([self.rows[center, x] for x in HIGHS], 2 * (order - 8), guard)
            self.exactly([self.rows[center, x] for x in MARKS], p_count, guard)
            for kind in ((8, 6), (8, 5)):
                self.exactly([self.reaches[center, x, kind] for x in OTHERS], int(kind == eighth), guard)
            self.at_most(extra, cap, guard)

    def build_maximum_twelve(self):
        self.exactly(list(self.twelve.values()), 4)
        for x in OTHERS:
            self.clause(-self.twelve[x], self.types[x, (8, 6)])
            for i in MARKS:
                self.clause(-self.twelve[x], -self.edge(i, x))
            contacts = [self.edge(i, x) for i in MARKS]
            contacts.extend(
                self.both(('maximum twelve crossing', x, y), self.twelve[y], self.edge(x, y))
                for y in OTHERS if x != y
            )
            self.exactly(contacts, 2, -self.twelve[x])
        for x, y in combinations(OTHERS, 2):
            self.clause(-self.twelve[x], -self.twelve[y], -self.edge(x, y))
        for x, y in combinations(MARKS, 2):
            self.clause(-self.edge(x, y))
        for center in MARKS:
            # The twelve chooses this center. Every common entrant is low-good.
            common = [self.rows[center, x] for x in MARKS if x != center]
            common.extend(
                self.both(('maximum twelve common', center, x), self.rows[center, x], self.twelve[x])
                for x in OTHERS
            )
            self.at_most(common, 2, -self.elevens[center])
            self.at_most(common, 3, self.elevens[center])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)

    for index, attachments in enumerate(ATTACHMENTS):
        stem = f'four-spoke-leaves-{index:02}'
        instance = FourSpokeLeaves(attachments)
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
                raise ValueError(f'{stem} {attachments} survived the projection')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
