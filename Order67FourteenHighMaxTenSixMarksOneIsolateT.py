"""Replay five through seven (10,7) highs at six marks with one isolate."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import write_lrat
from Order67FourteenHighMaxTenSixMarksOneIsolateNoT import (
    HIGHS,
    ISOLATE,
    LEAVES,
    MARK_TYPES,
    OUTSIDE,
    TYPES,
    OneIsolateNoTProjection,
)


REMAINDER = OUTSIDE[-1]
SINGLETONS = LEAVES[2:]
LOW_GOOD = ((9, 7), (10, 6), (10, 7))
FAMILIES = {
    # Number of T, size of the first endpoint class (zero at zero pairs),
    # and fixed remaining type where the seven-T reduction applies.
    'seven-t': ((7, 0, None), (7, 3, (9, 7)), (7, 3, (10, 6))),
    'five-six-t': ((5, 0, None), (6, 0, None), (5, 2, None), (6, 2, None), (6, 3, None)),
}


class OneIsolateTProjection(OneIsolateNoTProjection):
    # The parent provides the one-isolate type counters, capped high contacts,
    # and the directed overlap rule for rows with known raw allowances.
    def __init__(self, t_count, first_class_size, remainder_type):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.types = {(x, b, c): self.variables.id(('type', x, b, c))
                      for x in OUTSIDE for b, c in TYPES}
        self.rows = {i: {x: self.variables.id(('selected', i, x)) for x in HIGHS}
                     for i in HIGHS[1:]}
        self.good = {}
        self.thresholds = {}
        self.raw = {}
        self.ranks = {}
        self.exact_receivers = set()
        self.tight_leaf_flags = {}
        self.tens = OUTSIDE[:t_count]
        self.non_tens = OUTSIDE[t_count:]
        self.first_class = self.tens[:first_class_size]
        self.second_class = self.tens[first_class_size:]
        self.remainder_type = remainder_type
        self.build_graph()
        for x in (*LEAVES, *self.tens):
            self.build_row(x)
        self.build_overlap()
        self.order_columns()

    def build_graph(self):
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, (b, c) in MARK_TYPES.items():
            self.exactly(self.neighbors(x), b - c)
        pairs = int(bool(self.first_class))
        self.exactly([self.edge(x, y) for x, y in combinations(LEAVES, 2)], pairs)
        if pairs:
            self.clause(self.edge(*LEAVES[:2]))
        tens = []
        for x in OUTSIDE:
            edges = self.neighbors(x)
            self.exactly([self.types[x, b, c] for b, c in TYPES], 1)
            for b, c in TYPES:
                self.exactly(edges, b - c, self.types[x, b, c])
                if b == 10:
                    tens.append(self.types[x, b, c])
            self.good[x] = self.any_of(('outside low-good', x),
                                       [self.types[x, b, c] for b, c in LOW_GOOD])
        self.clause(*tens)
        self.clause(*(self.types[x, 10, 7] for x in OUTSIDE))
        for x in OUTSIDE:
            self.clause(self.types[x, 10, 7] * (1 if x in self.tens else -1))
        if self.remainder_type is not None:
            self.clause(self.types[REMAINDER, *self.remainder_type])

    def build_row(self, center):
        row = self.rows[center]
        active = self.types[center, 10, 7] if center in self.tens else None
        self.forbid_center_and_edges(center, row)
        for x in HIGHS:
            if x == center:
                continue
            if active is None:
                self.clause(-self.edge(center, x), row[x])
            else:
                self.clause(-active, -self.edge(center, x), row[x])
                self.clause(-row[x], active)
        domain = ((9, 7), (10, 5), (10, 6), (10, 7)) if active is not None else tuple(
            (b, c) for b, c in TYPES if b >= 7 and c >= 3
        )
        for x in OUTSIDE:
            self.clause(-row[x], *(self.types[x, b, c] for b, c in domain))
        self.exactly(list(row.values()), 7, active)
        grade = self.weighted(center, row, 'grade deficit', lambda k: 10 - k[0])
        deficit = self.weighted(center, row, 'spoke deficit', lambda k: 8 - k[1])
        shortage, excess = self.crossings(center, row, 3 if active is not None else 5)
        self.raw[center] = grade + excess
        budget = 5 if active is not None else 7
        self.ranks[center] = [(active, 2 if active is not None else 3, budget)]
        if active is None:
            self.at_most(self.raw[center], budget)
        else:
            self.exactly(self.raw[center], budget, active)
            self.exact_receivers.add((center, active))
            if self.first_class:
                self.refine_t_row(center, row)
            else:
                # The all-five-leaf rank is excluded in these zero-pair profiles.
                self.at_most([row[x] for x in LEAVES], 4, active)
        self.at_most(deficit + shortage, 6, active)

    def refine_t_row(self, center, row):
        first = center in self.first_class
        same_side = self.first_class if first else self.second_class
        endpoint = LEAVES[0] if first else LEAVES[1]
        self.clause(row[endpoint])
        for other in same_side:
            self.clause(-row[other])
        if self.remainder_type is not None:
            singles = [row[x] for x in SINGLETONS]
            self.exactly(singles, 3, -row[ISOLATE])
            self.exactly(singles, 2, row[ISOLATE])
            # R may be the third nonmark in A; a D may be the third in B.
            self.clause(-row[REMAINDER],
                        row[ISOLATE] * (1 if self.remainder_type == (10, 6) else -1))

    def order_columns(self):
        root = LEAVES[0]
        if self.first_class:
            groups = (SINGLETONS, self.first_class, self.second_class, self.non_tens)
        else:
            groups = (LEAVES[1:], self.tens, self.non_tens)
        for group in groups:
            for x, y in zip(group, group[1:]):
                self.order_pair(('root columns', x),
                                [self.rows[root][x], self.edge(root, x)],
                                [self.rows[root][y], self.edge(root, y)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write the selected family of DIMACS formulas and LRAT proofs.')
    parser.add_argument('--family', choices=tuple(FAMILIES), default='seven-t')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for index, profile in enumerate(FAMILIES[args.family]):
        instance = OneIsolateTProjection(*profile)
        stem = f'six-marks-one-isolate-{args.family}-{index:02}'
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
