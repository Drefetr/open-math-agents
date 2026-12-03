"""Old-low incidence refutation for exactly four (9,7) highs at independence twelve."""

import argparse
from itertools import combinations
from pathlib import Path
import subprocess

from pysat.card import CardEnc
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


HIGHS = tuple(range(14))
MARKS = tuple(range(4))
OTHERS = tuple(range(4, 14))
MARK_EDGES = {
    'empty': (),
    'edge': ((0, 1),),
    'matching': ((0, 1), (2, 3)),
    'fork': ((0, 1), (0, 2)),
    'path': ((0, 1), (1, 2), (2, 3)),
    'cycle': ((0, 1), (1, 2), (2, 3), (0, 3)),
}
EXPECTED_CASES = {'empty': 16, 'edge': 4, 'matching': 1, 'fork': 2, 'path': 1, 'cycle': 1}


class Projection:
    def __init__(self, geometry, complete_rows):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('chosen', i, x)) for i in MARKS for x in HIGHS}
        self.crossings = {}
        self.complete_rows = frozenset(complete_rows)
        self.chosen_nonmarks = {}
        self.degree_three = {}

        for i, j, k in combinations(HIGHS, 3):
            self.clause(-self.edge(i, j), -self.edge(i, k), -self.edge(j, k))
        for i, j in combinations(MARKS, 2):
            self.clause(self.edge(i, j) if (i, j) in geometry else -self.edge(i, j))
        for x in HIGHS:
            neighbors = [self.edge(x, y) for y in HIGHS if y != x]
            if x in MARKS:
                self.exactly(neighbors, 2)
            else:
                self.at_most(neighbors, 9)
                self.build_nonmark_flags(x, neighbors)

        for i in MARKS:
            self.build_row(i)
        for i, j in combinations(MARKS, 2):
            common = []
            for x in HIGHS:
                shared = self.both(('shared', i, j, x), self.rows[i, x], self.rows[j, x])
                if x in OTHERS:
                    shared = self.both(('shared low-good', i, j, x), shared, self.degree_three[x])
                common.append(shared)
            for guard in (self.rows[i, j], self.rows[j, i]):
                self.at_most(common, 2, guard)
        self.order_columns()

    def edge(self, x, y):
        return self.edges[min(x, y), max(x, y)]

    def clause(self, *literals):
        self.clauses.append(literals)

    def at_most(self, literals, bound, guard=None):
        if bound < 0:
            self.clause(*([] if guard is None else [-guard]))
        elif bound < len(literals):
            self.cardinality.append((literals, bound, guard))

    def exactly(self, literals, count, guard=None):
        self.at_most(literals, count, guard)
        self.at_most([-v for v in literals], len(literals) - count, guard)

    def both(self, name, first, second):
        flag = self.variables.id(name)
        self.clause(-flag, first)
        self.clause(-flag, second)
        self.clause(flag, -first, -second)
        return flag

    def build_nonmark_flags(self, x, neighbors):
        reaching = [self.rows[i, x] for i in MARKS]
        chosen = self.variables.id(('chosen nonmark', x))
        self.clause(-chosen, *reaching)
        for row in reaching:
            self.clause(-row, chosen)
        degree_three = self.variables.id(('three high neighbors', x))
        self.exactly(neighbors, 3, degree_three)
        more = self.variables.id(('at least four high neighbors', x))
        self.at_most([-e for e in neighbors], len(neighbors) - 4, more)
        self.exactly([degree_three, more], 1, chosen)
        self.chosen_nonmarks[x] = chosen
        self.degree_three[x] = degree_three

    def build_row(self, i):
        self.clause(-self.rows[i, i])
        self.exactly([self.rows[i, x] for x in HIGHS], 6)
        self.exactly([self.rows[i, x] for x in MARKS if x != i], 3 if i in self.complete_rows else 2)
        for x in HIGHS:
            if x != i:
                self.clause(-self.edge(i, x), self.rows[i, x])
        for x, y in combinations(HIGHS, 2):
            self.clause(-self.rows[i, x], -self.rows[i, y], -self.edge(x, y))

        for x in OTHERS:
            adjacent = [self.edge(x, y) for y in HIGHS if y != x]
            self.at_most([-v for v in adjacent], len(adjacent) - 3, self.rows[i, x])
            self.at_most(adjacent, 4 if i in self.complete_rows else 3, self.rows[i, x])
        for x in HIGHS:
            contacts = [
                self.both(('crossing', i, x, y), self.rows[i, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.crossings[i, x] = contacts
            self.at_most(contacts, 2)
            if i not in self.complete_rows:
                self.at_most([-v for v in contacts], len(contacts) - 2, -self.rows[i, x])

    def order_columns(self):
        # A single nonmark permutation sorts the column of row membership and source adjacency.
        for x, y in zip(OTHERS, OTHERS[1:]):
            left = [self.rows[i, x] for i in MARKS] + [self.edge(i, x) for i in MARKS]
            right = [self.rows[i, y] for i in MARKS] + [self.edge(i, y) for i in MARKS]
            self.order_pair(('high prefix', x), left, right)

    def order_pair(self, name, left, right):
        equal_prefix = self.variables.id((*name, 0))
        self.clause(equal_prefix)
        for position, (a, b) in enumerate(zip(left, right, strict=True)):
            self.clause(-equal_prefix, -a, b)
            equal_next = self.variables.id((*name, position + 1))
            self.clause(-equal_prefix, -a, -b, equal_next)
            self.clause(-equal_prefix, a, b, equal_next)
            equal_prefix = equal_next

    def append_native(self, solver):
        solver.append_formula(self.clauses)
        for literals, bound, guard in self.cardinality:
            if guard is None:
                solver.add_atmost(literals, bound)
            else:
                slack = len(literals) - bound
                solver.add_atmost([*literals, *([guard] * slack)], len(literals))

    def cnf_clauses(self):
        pool = IDPool(start_from=self.variables.top + 1)
        yield from self.clauses
        for literals, bound, guard in self.cardinality:
            rows = CardEnc.atmost(literals, bound, vpool=pool).clauses
            if guard is None:
                yield from rows
            else:
                yield from ([-guard, *row] for row in rows)


class MarkedIncidence(Projection):
    def __init__(self, geometry, complete_rows):
        super().__init__(geometry, complete_rows)
        # Set aside four distinct singleton masks at each R. The remaining
        # three incidences per R occupy at most twelve physical lows.
        lows = tuple(range(12))
        masks = {j: [self.variables.id(('low contact', j, x)) for x in HIGHS] for j in lows}
        for j, mask in masks.items():
            for x in OTHERS:
                self.clause(-mask[x], *(mask[i] for i in MARKS))
            self.at_most(mask, 5)
            for (x, y), edge in self.edges.items():
                self.clause(-edge, -mask[x], -mask[y])
        for j in lows[:-1]:
            self.order_pair(('low prefix', j), masks[j], masks[j + 1])

        for x in HIGHS:
            represented = [mask[x] for mask in masks.values()]
            if x in MARKS:
                self.exactly(represented, 3)
            else:
                neighbors = [self.edge(x, y) for y in HIGHS if y != x]
                self.at_most(represented, 7)
                self.at_most(neighbors + represented, 9)

        for i in MARKS:
            retained = []
            discarded = []
            for j in lows:
                mask = masks[j]
                selected_contacts = [
                    self.both(('selected low contact', i, j, x), mask[x], self.rows[i, x])
                    for x in HIGHS
                ]
                self.at_most(selected_contacts, 2)
                moved = self.variables.id(('discarded', i, j))
                self.clause(-moved, mask[i])
                if i not in self.complete_rows:
                    self.exactly(selected_contacts, 2, moved)
                else:
                    # At most one selected (9,5) entrant can lack a bare
                    # edge to its defining low. Its swap partner is low-good.
                    self.clause(-moved, *selected_contacts)
                for contact in selected_contacts:
                    self.clause(-mask[i], moved, -contact)
                discarded.append(moved)
                retained.append(self.both(('retained', i, j), mask[i], -moved))
            self.exactly(discarded, 2)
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
                if x in OTHERS and i in self.complete_rows:
                    guards.append(-self.degree_three[x])
                self.clause(*guards, *witnesses)

            # R cannot accept an independent append. A peer R or a selected
            # T is pure, so misses the entire old neighborhood ordinarily
            # when it has no bare edge to the mark or to any old neighbor.
            for x in HIGHS:
                if x == i:
                    continue
                common = [
                    self.both(('common high', i, x, y), self.edge(i, y), self.edge(x, y))
                    for y in HIGHS if y not in (i, x)
                ] + [
                    self.both(('common low', i, x, j), masks[j][i], masks[j][x])
                    for j in lows
                ]
                condition = [self.edge(i, x), *common]
                if x in MARKS:
                    self.clause(*condition)
                else:
                    self.clause(-self.chosen_nonmarks[x], -self.degree_three[x], *condition)


def marked_profiles(geometry):
    eligible = tuple(i for i in MARKS if all(i in pair for pair in geometry))
    for count in range(len(eligible) + 1):
        yield from combinations(eligible, count)


def write_lrat(instance, directory, stem, cadical):
    cnf_path = directory / f'{stem}.cnf'
    proof_path = directory / f'{stem}.lrat'
    clauses = list(instance.cnf_clauses())
    CNF(from_clauses=clauses, by_ref=True).to_file(str(cnf_path))
    result = subprocess.run(
        [cadical, '-q', '--lrat', str(cnf_path), str(proof_path)],
        stdout=subprocess.DEVNULL,
        check=False,
    )
    if result.returncode != 20 or not proof_path.is_file():
        raise ValueError(f'{stem}: CaDiCaL exited {result.returncode} without a confirmed UNSAT certificate')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for name, geometry in MARK_EDGES.items():
        count = 0
        for index, complete in enumerate(marked_profiles(geometry)):
            instance = MarkedIncidence(geometry, complete)
            if args.lrat_dir is not None:
                write_lrat(instance, args.lrat_dir, f'{name}-{index:02}', args.cadical)
                count += 1
                continue
            with Solver(name=args.solver) as solver:
                if args.solver == 'cadical195':
                    solver.append_formula(instance.cnf_clauses())
                else:
                    instance.append_native(solver)
                if solver.solve():
                    raise ValueError(f'Surviving old-low incidence for {name}, three-peer rows {complete}')
            count += 1
        if count != EXPECTED_CASES[name]:
            raise ValueError(f'Unexpected profile count at {name}: {count}')
        if args.lrat_dir is not None:
            print(f'{name}: wrote {count} LRAT certificates', flush=True)
        else:
            print(f'{name}: {args.solver} UNSAT for {count} profiles', flush=True)


if __name__ == '__main__':
    main()
