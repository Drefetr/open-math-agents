"""Refute seven seven-spoke highs when (9,7) and (9,6) are absent."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


OUTSIDE = tuple(range(7))
SUPPORTS = ((3, 5, 4), (2, 2, 4), (2, 0, 2))
STEM = 'seven-spoke-leaves-00'


class SevenSpokeLeaves(Projection):
    def __init__(self):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(OUTSIDE, 2)}
        self.attachments = {
            x: [self.variables.id(('attachments at least', x, k)) for k in range(1, 8)]
            for x in OUTSIDE
        }
        for x, y, z in combinations(OUTSIDE, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for bits in self.attachments.values():
            for first, following in zip(bits, bits[1:]):
                self.clause(-following, first)
        for x, y in zip(OUTSIDE, OUTSIDE[1:]):
            for first, following in zip(self.attachments[x], self.attachments[y], strict=True):
                self.clause(-following, first)
        self.exactly([bit for bits in self.attachments.values() for bit in bits], 7)
        for root in OUTSIDE:
            candidates = tuple(x for x in OUTSIDE if x != root)
            rows = []
            for width, attachment_count, degree in SUPPORTS:
                for selected in combinations(candidates, width):
                    row = self.variables.id(('support', root, degree, selected))
                    self.build_row(root, selected, attachment_count, degree, row)
                    rows.append(row)
            self.exactly(rows, 1, self.attachments[root][0])

    def build_row(self, root, selected, attachment_count, degree, row):
        self.clause(-row, self.attachments[root][0])
        for x, y in combinations(selected, 2):
            self.clause(-row, -self.edge(x, y))
        self.exactly([bit for x in selected for bit in self.attachments[x]], attachment_count, row)
        for x in selected:
            neighbors = [self.edge(x, y) for y in OUTSIDE if x != y]
            self.exactly(neighbors + self.attachments[x], degree, row)
        for x in OUTSIDE:
            if x not in selected:
                crossings = [self.edge(x, y) for y in selected]
                self.exactly(crossings + self.attachments[x], 2 + (x == root), row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lrat-dir', type=Path, help='Write the DIMACS formula and LRAT certificate.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    instance = SevenSpokeLeaves()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
        write_lrat(instance, args.lrat_dir, STEM, args.cadical)
        print(f'{STEM}: wrote LRAT certificate')
        return
    for name in ('gluecard4', 'minicard'):
        with Solver(name=name) as solver:
            instance.append_native(solver)
            if solver.solve():
                raise ValueError(f'Surviving attachment pattern in {name}')
        print(f'{STEM}: {name} UNSAT')


if __name__ == '__main__':
    main()
