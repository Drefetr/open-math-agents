"""High-only replay for six seven-spoke highs without a (9,6) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
SOURCES = HIGHS[:6]
OTHERS = HIGHS[6:]
EXPECTED_PROFILES = 47


def partitions(total, limit):
    """List the nonincreasing positive parts of an attachment count."""
    if total == 0:
        yield ()
        return
    for first in range(1, min(total, limit) + 1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def profiles():
    for pairs in range(4):
        remaining = len(SOURCES) - 2 * pairs
        for grade_sevens in range(remaining + 1):
            leaves = remaining - grade_sevens
            for attachments in partitions(leaves, leaves):
                yield pairs, grade_sevens, attachments


class SixSpokeLeaves(Projection):
    def __init__(self, pairs, grade_sevens, attachments):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {p: self.variables.id(('edge', *p)) for p in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('chosen', i, x)) for i in SOURCES for x in HIGHS}
        self.elevens = {i: self.variables.id(('eleven', i)) for i in SOURCES}
        self.degree_five = {x: self.variables.id(('five bare highs', x)) for x in OTHERS}

        matched = {(i, i + 1) for i in range(0, 2 * pairs, 2)}
        isolates = SOURCES[2 * pairs:2 * pairs + grade_sevens]
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, y in combinations(SOURCES, 2):
            self.clause(self.edge(x, y) if (x, y) in matched else -self.edge(x, y))
        for x in SOURCES:
            self.exactly([self.edge(x, y) for y in HIGHS if y != x], int(x not in isolates))

        first = 2 * pairs + grade_sevens
        for x, count in zip(OTHERS, attachments):
            for i in SOURCES[first:first + count]:
                self.clause(self.edge(i, x))
            first += count
        for x in OTHERS:
            neighbors = [self.edge(x, y) for y in HIGHS if y != x]
            self.at_most(neighbors, 9)
            self.exactly(neighbors, 5, self.degree_five[x])

        for i in SOURCES:
            self.build_row(i, isolates)
        for i, j in combinations(SOURCES, 2):
            common = [
                self.both(('shared', i, j, x), self.rows[i, x], self.rows[j, x])
                for x in HIGHS
            ]
            for source, chooser in ((i, j), (j, i)):
                directed = self.rows[chooser, source]
                self.at_most(common, 3, directed)
                short = self.both(('directed ten', source, chooser), directed,
                                  -self.elevens[source])
                self.at_most(common, 2, short)

        free = OTHERS[len(attachments):]
        for x, y in zip(free, free[1:]):
            left = [self.rows[i, x] for i in SOURCES] + [self.edge(i, x) for i in SOURCES]
            right = [self.rows[i, y] for i in SOURCES] + [self.edge(i, y) for i in SOURCES]
            self.order_pair(('high prefix', x), left, right)

        if pairs == 0 and grade_sevens == 0 and attachments == (3, 3):
            self.exclude_two_triple_skeletons()

    def build_row(self, i, isolates):
        eleven = self.elevens[i]
        for x in sorted(set(isolates) | {i}):
            self.clause(-self.rows[i, x])
        selected_sources = [self.rows[i, x] for x in SOURCES]
        selected_others = [self.rows[i, x] for x in OTHERS]
        self.exactly(selected_sources, 1, -eleven)
        self.exactly(selected_others, 3, -eleven)
        self.exactly(selected_sources, 4, eleven)
        self.exactly(selected_others, 2, eleven)
        for x, y in combinations(HIGHS, 2):
            self.clause(-self.rows[i, x], -self.rows[i, y], -self.edge(x, y))
        for x in HIGHS:
            contacts = [
                self.both(('crossing', i, x, y), self.rows[i, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.at_most(contacts, 0 if x == i else 2)

        extra_deficits = []
        for x in OTHERS:
            four = self.both(('selected degree four', i, x), self.rows[i, x],
                             -self.degree_five[x])
            self.exactly([self.edge(x, y) for y in HIGHS if y != x], 4, four)
            extra_deficits.append(self.both(('selected degree five', i, x), self.rows[i, x],
                                            self.degree_five[x]))
        self.at_most(extra_deficits, 1)

    def exclude_two_triple_skeletons(self):
        # In this skeleton a chosen vertex on the size-two side of K2,4
        # has type (9,5), whose bare nine has no possible terminal.
        hubs = OTHERS[:2]
        unattached = OTHERS[2:]
        for centers in combinations(unattached, 2):
            skeleton = {hubs} | {
                edge for edge in combinations(unattached, 2)
                if (edge[0] in centers) != (edge[1] in centers)
            }
            different = [
                -self.edge(*edge) if edge in skeleton else self.edge(*edge)
                for edge in combinations(OTHERS, 2)
            ]
            for x in centers:
                for i in SOURCES:
                    self.clause(-self.rows[i, x], *different)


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
        stem = f'six-spoke-leaves-{index:02}'
        instance = SixSpokeLeaves(*profile)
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
                model = {literal for literal in solver.get_model() if literal > 0}
                edges = tuple(edge for edge, variable in instance.edges.items() if variable in model)
                rows = tuple(tuple(x for x in HIGHS if instance.rows[i, x] in model) for i in SOURCES)
                raise ValueError(f'{stem} {profile} survived with edges {edges} and rows {rows}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
