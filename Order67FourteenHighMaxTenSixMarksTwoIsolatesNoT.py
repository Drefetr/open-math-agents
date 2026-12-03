"""Replay six eight-spoke marks with two isolates and no (10,7) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
ISOLATES = HIGHS[:2]
LEAVES = HIGHS[2:6]
OUTSIDE = HIGHS[6:]
TYPES = tuple((b, c) for b in range(6, 11) for c in range(min(7, b) + 1)
              if (b, c) != (10, 7))
LEAF_TYPES = ((9, 7), (10, 6), (10, 5), (10, 4))
LOW_GOOD = ((9, 7), (10, 6))
MARK_TYPES = dict.fromkeys(ISOLATES, (8, 8)) | dict.fromkeys(LEAVES, (9, 8))


class SixMarkNoTProjection(Projection):
    def __init__(self, pairs):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.types = {(x, b, c): self.variables.id(('type', x, b, c))
                      for x in OUTSIDE for b, c in TYPES}
        self.rows = {i: {x: self.variables.id(('selected', i, x)) for x in HIGHS} for i in LEAVES}
        self.good = {}
        self.type_thresholds = {}
        self.raw_cost = {}
        # Each profile records the rank flag, number of discarded old lows, and raw allowance.
        self.ranks = {x: [(None, 3, 0)] for x in LEAVES}
        self.build_high_graph(pairs)
        for center in LEAVES:
            self.build_leaf(center)
        # One or two marked pairs are already excluded by the leaf rows.
        if pairs == 0:
            for center in OUTSIDE:
                self.build_d(center)
        self.build_overlap()
        self.order_root_columns()

    def build_high_graph(self, pairs):
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, (b, c) in MARK_TYPES.items():
            self.exactly(self.neighbors(x), b - c)
        self.exactly([self.edge(x, y) for x, y in combinations(LEAVES, 2)], pairs)
        ten_flags = []
        for x in OUTSIDE:
            edges = self.neighbors(x)
            self.exactly([self.types[x, b, c] for b, c in TYPES], 1)
            for b, c in TYPES:
                self.exactly(edges, b - c, self.types[x, b, c])
                if b == 10:
                    ten_flags.append(self.types[x, b, c])
            self.good[x] = self.any_of(('outside low-good', x),
                                       [self.types[x, *kind] for kind in LOW_GOOD])
        self.clause(*ten_flags)

    def any_of(self, name, literals):
        flag = self.variables.id(name)
        self.clause(-flag, *literals)
        for literal in literals:
            self.clause(flag, -literal)
        return flag

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def independent(self, row):
        for (x, y), edge in self.edges.items():
            self.clause(-row[x], -row[y], -edge)

    def grade_and_deficit(self, name, row, outside_types, cost=False):
        # Threshold flags represent the chosen grade and spoke deficit with unit weights.
        def grade(b):
            return 10 - b if cost else b - 5

        grades = [row[x] for x, (b, _) in MARK_TYPES.items() for _ in range(grade(b))]
        deficits = []
        for x in OUTSIDE:
            for axis, levels, fits, flags in (
                ('grade cost' if cost else 'grade credit', range(1, 5 if cost else 6),
                 lambda kind, level: grade(kind[0]) >= level, grades),
                ('spoke deficit', range(1, 9), lambda kind, level: 8 - kind[1] >= level, deficits),
            ):
                for level in levels:
                    options = [kind for kind in outside_types if fits(kind, level)]
                    if not options:
                        continue
                    if len(options) == len(outside_types):
                        flags.append(row[x])
                        continue
                    key = (axis, x, tuple(options))
                    if key not in self.type_thresholds:
                        self.type_thresholds[key] = self.any_of(
                            ('type threshold', *key), [self.types[x, *kind] for kind in options]
                        )
                    flags.append(self.both(('selected threshold', name, x, axis, level),
                                           row[x], self.type_thresholds[key]))
        return grades, deficits

    def crossing_costs(self, center, row, limit):
        shortage = []
        excess = []
        for x in HIGHS:
            if x == center:
                continue
            crossings = [
                self.both(('crossing', center, x, y), row[y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.at_most(crossings, limit)
            max_contact = (MARK_TYPES[x][0] - MARK_TYPES[x][1]) if x in MARK_TYPES else limit
            for minimum in range(1, max(max_contact, 2) + 1):
                flag = self.variables.id(('crossing threshold', center, x, minimum))
                self.at_most(crossings, minimum - 1, -flag)
                self.at_most([-v for v in crossings], len(crossings) - minimum, flag)
                if minimum <= 2:
                    shortage.append(self.both(('omitted shortage', center, x, minimum), -row[x], -flag))
                else:
                    excess.append(flag)
        return shortage, excess

    def build_leaf(self, center):
        row = self.rows[center]
        self.clause(-row[center])
        self.exactly(list(row.values()), 7)
        self.independent(row)
        for x in HIGHS:
            if x != center:
                self.clause(-self.edge(center, x), row[x])
        for x in OUTSIDE:
            self.clause(-row[x], *(self.types[x, *kind] for kind in LEAF_TYPES))
        grades, deficits = self.grade_and_deficit(center, row, LEAF_TYPES)
        # Seven chosen grades sum to 63 and leave no off-center excess.
        self.exactly(grades, 28)
        shortage, _ = self.crossing_costs(center, row, 2)
        self.at_most(deficits + shortage, 6)
        self.raw_cost[center] = []

    def build_d(self, center):
        active = self.types[center, 10, 6]
        row = {x: self.variables.id(('D selected', center, x)) for x in HIGHS}
        self.rows[center] = row
        self.clause(-row[center])
        self.independent(row)
        for x in HIGHS:
            self.clause(-row[x], active)
            if x != center:
                self.clause(-active, -self.edge(center, x), row[x])
        grade, deficits = self.grade_and_deficit(center, row, TYPES, cost=True)
        shortage, excess = self.crossing_costs(center, row, 8)
        self.raw_cost[center] = grade + excess
        self.ranks[center] = []
        # Width, discarded old lows, raw allowance, and marked cap for XI and XII.
        for width, moves, raw, cap in ((6, 1, 4, 10), (8, 2, 10, 8)):
            rank = self.variables.id(('D width', center, width))
            self.clause(-rank, active)
            self.exactly(list(row.values()), width, rank)
            self.at_most(self.raw_cost[center], raw, rank)
            self.at_most(deficits + shortage, cap, rank)
            self.ranks[center].append((rank, moves, raw))
        self.clause(-active, *(rank for rank, _, _ in self.ranks[center]))
        self.at_most([rank for rank, _, _ in self.ranks[center]], 1)

    def common_low_good(self, first, second):
        name = first, second
        first_row = self.rows[first]
        second_row = self.rows[second]
        shared_marks = [
            self.both(('common low-good mark', name, x), first_row[x], second_row[x])
            for x in MARK_TYPES
        ]
        shared_outside = []
        for x in OUTSIDE:
            shared = self.both(('common outside', name, x), first_row[x], second_row[x])
            shared_outside.append(self.both(('common low-good outside', name, x), shared, self.good[x]))
        return shared_marks + shared_outside

    def build_overlap(self):
        for a, b in combinations(self.rows, 2):
            common = self.common_low_good(a, b)
            for source, receiver in ((a, b), (b, a)):
                for source_rank, moves, _ in self.ranks[source]:
                    for receiver_rank, _, raw in self.ranks[receiver]:
                        keys = (source, receiver, source_rank, receiver_rank)
                        guard = self.rows[receiver][source]
                        if source_rank is not None:
                            guard = self.both(('overlap source', *keys), guard, source_rank)
                        if receiver_rank is not None:
                            guard = self.both(('overlap receiver', *keys), guard, receiver_rank)
                        self.at_most(common + self.raw_cost[receiver], moves + raw, guard)

    def order_root_columns(self):
        root = LEAVES[0]
        for group in (ISOLATES, LEAVES[1:], OUTSIDE):
            for x, y in zip(group, group[1:]):
                left = [self.rows[root][x], self.edge(root, x)]
                right = [self.rows[root][y], self.edge(root, y)]
                self.order_pair(('root column', x), left, right)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write formulas and LRAT proofs for the three profiles.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for pairs in range(3):
        instance = SixMarkNoTProjection(pairs)
        stem = f'six-marks-two-isolates-no-t-{pairs:02}'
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
                raise ValueError(f'{stem}: unexpected satisfiable projection')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
