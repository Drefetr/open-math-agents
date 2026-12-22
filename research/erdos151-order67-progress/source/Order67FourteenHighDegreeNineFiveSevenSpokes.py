"""Old-low incidence refutation for five (9,7) highs with eleven terminals."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
GEOMETRIES = {
    'empty': (),
    'edge': ((0, 1),),
    'matching': ((0, 1), (2, 3)),
    'two-edge-path': ((0, 1), (1, 2)),
    'path-and-edge': ((0, 1), (1, 2), (3, 4)),
    'three-edge-path': ((0, 1), (1, 2), (2, 3)),
    'four-edge-path': ((0, 1), (1, 2), (2, 3), (3, 4)),
    'four-cycle': ((0, 1), (1, 2), (2, 3), (0, 3)),
    'five-cycle': ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)),
}


class ElevenMarkIncidence(Projection):
    def __init__(self, geometry, *, mark_count, reserve, low_limit=None, include_lows=True):
        self.marks = HIGHS[:mark_count]
        self.others = HIGHS[mark_count:]
        self.incidence_count = 7 - reserve
        slots = mark_count * self.incidence_count
        self.lows = tuple(range(slots if low_limit is None else min(slots, low_limit)))
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {p: self.variables.id(('edge', *p)) for p in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('chosen', i, x)) for i in self.marks for x in HIGHS}
        self.crossings = {}
        self.two_peers = {i: self.variables.id(('two peers', i)) for i in self.marks}
        self.chosen_nonmarks = {}
        self.degree_three = {}
        for i, j, k in combinations(HIGHS, 3):
            self.clause(-self.edge(i, j), -self.edge(i, k), -self.edge(j, k))
        for i, j in combinations(self.marks, 2):
            self.clause(self.edge(i, j) if (i, j) in geometry else -self.edge(i, j))
        for x in HIGHS:
            neighbors = [self.edge(x, y) for y in HIGHS if x != y]
            if x in self.marks:
                self.exactly(neighbors, 2)
            else:
                self.at_most(neighbors, 9)
                self.build_nonmark_flags(x, neighbors, [self.rows[i, x] for i in self.marks])

        for i in self.marks:
            self.build_eleven_row(i)
        for i, j in combinations(self.marks, 2):
            common = []
            for x in HIGHS:
                flag = self.both(('shared', i, j, x), self.rows[i, x], self.rows[j, x])
                if x in self.others:
                    flag = self.both(('shared low-good', i, j, x), flag, self.degree_three[x])
                common.append(flag)
            self.at_most(common, self.swap_count(j), self.rows[i, j])
            self.at_most(common, self.swap_count(i), self.rows[j, i])

        for x, y in zip(self.others, self.others[1:]):
            left = [self.rows[i, x] for i in self.marks] + [self.edge(i, x) for i in self.marks]
            right = [self.rows[i, y] for i in self.marks] + [self.edge(i, y) for i in self.marks]
            self.order_pair(('high prefix', x), left, right)
        if include_lows:
            self.marked_incidence()

    def swap_count(self, mark):
        return 2

    def build_eleven_row(self, i):
        self.clause(-self.rows[i, i])
        self.exactly([self.rows[i, x] for x in HIGHS], 6)
        peers = [self.rows[i, j] for j in self.marks if j != i]
        self.exactly(peers, 2, self.two_peers[i])
        self.at_most([-flag for flag in peers], len(peers) - 3, -self.two_peers[i])
        for x in HIGHS:
            if x != i:
                self.clause(-self.edge(i, x), self.rows[i, x])
        for x, y in combinations(HIGHS, 2):
            self.clause(-self.rows[i, x], -self.rows[i, y], -self.edge(x, y))

        for x in HIGHS:
            contacts = [
                self.both(('crossing', i, x, y), self.rows[i, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.crossings[i, x] = contacts
            self.at_most(contacts, 2)

    def marked_incidence(self):
        # The allocated masks record the lows left after reserving exclusive
        # retained lows at each source. Empty masks pad shorter lists.
        masks = {j: [self.variables.id(('low contact', j, x)) for x in HIGHS] for j in self.lows}
        for mask in masks.values():
            for x in self.others:
                self.clause(-mask[x], *(mask[i] for i in self.marks))
            self.at_most(mask, 5)
            for (x, y), edge in self.edges.items():
                self.clause(-edge, -mask[x], -mask[y])
        for j in self.lows[:-1]:
            self.order_pair(('low prefix', j), masks[j], masks[j + 1])

        for x in HIGHS:
            represented = [mask[x] for mask in masks.values()]
            if x in self.marks:
                self.exactly(represented, self.incidence_count)
            else:
                neighbors = [self.edge(x, y) for y in HIGHS if y != x]
                self.at_most(represented, 7)
                self.at_most(neighbors + represented, 9)

        for i in self.marks:
            retained = []
            discarded = []
            for j in self.lows:
                mask = masks[j]
                hits = [
                    self.both(('selected low contact', i, j, x), mask[x], self.rows[i, x])
                    for x in HIGHS
                ]
                self.at_most(hits, 2)
                moved = self.variables.id(('discarded', i, j))
                self.clause(-moved, mask[i])
                full_witnesses = self.both(('two-peer discard', i, j), moved, self.two_peers[i])
                self.exactly(hits, 2, full_witnesses)
                for contact in hits:
                    self.clause(-mask[i], moved, -contact)
                discarded.append(moved)
                retained.append(self.both(('retained', i, j), mask[i], -moved))
            self.exactly(discarded, self.swap_count(i))
            for x in HIGHS:
                if x == i:
                    continue
                extra = [
                    self.both(('retained contact', i, j, x), kept, masks[j][x])
                    for j, kept in enumerate(retained)
                ]
                self.at_most(self.crossings[i, x] + extra, 2)
                witnesses = [
                    self.both(('discarded contact', i, j, x), removed, masks[j][x])
                    for j, removed in enumerate(discarded)
                ]
                guards = [-self.rows[i, x], self.edge(i, x)]
                if x in self.others:
                    guards.append(-self.degree_three[x])
                self.clause(*guards, *witnesses)

                common_high = [
                    self.both(('common high', i, x, y), self.edge(i, y), self.edge(x, y))
                    for y in HIGHS if y not in (i, x)
                ]
                common_low = [
                    self.both(('common low', i, x, j), masks[j][i], masks[j][x])
                    for j in self.lows
                ]
                guards = [self.edge(i, x), *common_high, *common_low]
                if x in self.others:
                    guards.extend([-self.chosen_nonmarks[x], -self.degree_three[x]])
                self.clause(*guards)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for name, geometry in GEOMETRIES.items():
        projection = ElevenMarkIncidence(geometry, mark_count=5, reserve=3)
        if args.lrat_dir is not None:
            write_lrat(projection, args.lrat_dir, f'{name}-00', args.cadical)
            print(f'{name}: wrote LRAT certificate', flush=True)
            continue
        with Solver(name=args.solver) as solver:
            if args.solver == 'cadical195':
                solver.append_formula(projection.cnf_clauses())
            else:
                projection.append_native(solver)
            if solver.solve():
                raise ValueError(f'Surviving old-low incidence for five marks with geometry {name}')
        print(f'{name}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
