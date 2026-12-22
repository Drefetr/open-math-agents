"""Replay the six-mark projection with two isolates and eight (10,7) highs."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = range(14)
ISOLATES = (0, 1)
LEAVES = tuple(range(2, 6))
TENS = tuple(range(6, 14))
CENTERS = (*LEAVES, *TENS)


class SixMarkProjection(Projection):
    def __init__(self):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('high edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.rows = {x: {y: self.variables.id(('chosen', x, y)) for y in HIGHS} for x in CENTERS}
        self.raw_cost = {}
        self.add_high_graph()
        for x in CENTERS:
            self.add_row(x)
        self.add_overlaps()

    def add_high_graph(self):
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x in HIGHS:
            high_degree = 0 if x in ISOLATES else 1 if x in LEAVES else 3
            self.exactly([self.edge(x, y) for y in HIGHS if y != x], high_degree)

    def add_row(self, x):
        row = self.rows[x]
        self.clause(-row[x])
        self.exactly(list(row.values()), 7)
        for (y, z), edge in self.edges.items():
            self.clause(-row[y], -row[z], -edge)
        for y in HIGHS:
            if y != x:
                self.clause(-self.edge(x, y), row[y])
        deficits = [row[y] for y in TENS]
        grade = [row[y] for y in ISOLATES for _ in range(2)] + [row[y] for y in LEAVES]
        shortage = []
        excess = []
        for y in HIGHS:
            if y == x:
                continue
            crossings = [self.both(('crossing', x, y, z), self.edge(y, z), row[z])
                         for z in HIGHS if y != z]
            limits = 0 if y in ISOLATES else 1 if y in LEAVES else 3
            for minimum in range(1, max(2, limits) + 1):
                flag = self.variables.id(('crossing threshold', x, y, minimum))
                self.at_most(crossings, minimum - 1, -flag)
                self.at_most([-v for v in crossings], len(crossings) - minimum, flag)
                if minimum <= 2:
                    shortage.append(self.both(('omitted shortage', x, y, minimum), -row[y], -flag))
                else:
                    excess.append(flag)
        self.raw_cost[x] = grade + excess
        self.at_most(deficits + shortage, 6)
        self.at_most(self.raw_cost[x], 5 if x in TENS else 7)
        if x in TENS:
            self.exactly([row[y] for y in ISOLATES], 1)
            self.exactly([row[y] for y in LEAVES], 3)
            self.exactly([row[y] for y in TENS], 3)
            self.at_most(excess, 0)

    def add_overlaps(self):
        for first, second in combinations(CENTERS, 2):
            common = [self.both(('common', first, second, y), self.rows[first][y], self.rows[second][y])
                      for y in HIGHS]
            for source, receiver in ((first, second), (second, first)):
                moves = 2 if source in TENS else 3
                allowance = 5 if receiver in TENS else 7
                self.at_most(common + self.raw_cost[receiver], moves + allowance, self.rows[receiver][source])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write the formula and LRAT proof.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()

    instance = SixMarkProjection()
    stem = 'six-marks-two-isolates-all-t-00'
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
        write_lrat(instance, args.lrat_dir, stem, args.cadical)
        print(f'{stem}: wrote LRAT certificate', flush=True)
        return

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
