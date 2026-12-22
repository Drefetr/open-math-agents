"""High-only replay for five seven-spoke highs with a (9,6) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
MARKS = HIGHS[:5]
EXPECTED_PROFILES = 12
TYPES = ((9, 5), (9, 4), (8, 6))
LOW_GOOD = ((9, 5), (8, 6))
GENERAL_TYPES = tuple(
    (grade, spokes) for grade in range(6, 10) for spokes in range(7)
    if (grade, spokes) != (9, 6)
)
# Order, selected marks, selected T, selected outside types, extra shortage, high triple excess.
RANKS = (
    (10, 1, 2, ((9, 5), (9, 5)), 0, 0),
    (10, 1, 3, ((9, 5),), 1, 0),
    (10, 1, 3, ((9, 4),), 0, 0),
    (10, 1, 4, (), 2, 0),
    (10, 0, 4, ((8, 6),), 0, 0),
    (10, 0, 5, (), 0, 1),
    (11, 4, 3, (), 1, 0),
    (11, 4, 2, ((9, 5),), 0, 0),
)


class TCenterRows(Projection):
    def __init__(self, t_count, grade_seven):
        self.t_vertices = HIGHS[5:5 + t_count]
        self.outside = HIGHS[5 + t_count:]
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
        self.types = {(x, kind): self.variables.id(('outside type', x, kind))
                      for x in self.outside for kind in GENERAL_TYPES}

        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x in MARKS:
            self.exactly(self.neighbors(x), int(x not in self.isolates))
        for x in self.t_vertices:
            self.exactly(self.neighbors(x), 3)
        for x in self.outside:
            self.at_most(self.neighbors(x), 9)
            self.exactly([self.types[x, kind] for kind in GENERAL_TYPES], 1)
            for grade, spokes in GENERAL_TYPES:
                self.exactly(self.neighbors(x), grade - spokes, self.types[x, (grade, spokes)])
        for i in self.t_vertices:
            self.build_t_row(i)
        self.build_overlap()
        self.order_root_columns()
        self.build_global_twelve()

    def order_root_columns(self):
        root = self.t_vertices[0]
        groups = (MARKS[len(self.isolates):], self.t_vertices[1:], self.outside)
        for group in groups:
            for x, y in zip(group, group[1:]):
                left = [self.rows[root, x], self.edge(root, x)]
                right = [self.rows[root, y], self.edge(root, y)]
                self.order_pair(('root column order', x), left, right)

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def threshold(self, center, x, contacts, minimum):
        hit = self.variables.id(('T crossing at least', center, x, minimum))
        self.at_most(contacts, minimum - 1, -hit)
        self.at_most([-contact for contact in contacts], len(contacts) - minimum, hit)
        return hit

    def build_t_row(self, center):
        row = {x: self.rows[center, x] for x in HIGHS}
        self.exactly([self.ranks[center, rank] for rank in RANKS], 1)
        for x in sorted(self.isolates | {center}):
            self.clause(-row[x])
        for x in HIGHS:
            if x != center:
                self.clause(-self.edge(center, x), row[x])
        for x in self.outside:
            self.clause(-row[x], *(self.types[x, kind] for kind in TYPES))
        for x, y in combinations(HIGHS, 2):
            self.clause(-row[x], -row[y], -self.edge(x, y))

        shortage = []
        triples = []
        for x in HIGHS:
            if x == center:
                continue
            contacts = [
                self.both(('T crossing', center, x, y), row[y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.at_most(contacts, 3)
            triples.append(self.threshold(center, x, contacts, 3))
            for minimum in range(1, 2 if x in MARKS else 3):
                hit = self.threshold(center, x, contacts, minimum)
                shortage.append(self.both(('T extra shortage', center, x, minimum), -row[x], -hit))

        chosen_types = {
            kind: [
                self.both(('T chooses type', center, x, kind), row[x], self.types[x, kind])
                for x in self.outside
            ]
            for kind in TYPES
        }
        for rank in RANKS:
            _, p_count, t_count, types, short, extra = rank
            guard = self.ranks[center, rank]
            self.exactly([row[x] for x in MARKS], p_count, guard)
            self.exactly([row[x] for x in self.t_vertices], t_count, guard)
            for kind, flags in chosen_types.items():
                self.exactly(flags, types.count(kind), guard)
            self.exactly(shortage, short, guard)
            self.exactly(triples, extra, guard)

    def build_overlap(self):
        good_choices = (*MARKS, *self.t_vertices)
        for i, j in combinations(self.t_vertices, 2):
            common = [
                self.both(('common low-good', i, j, x), self.rows[i, x], self.rows[j, x])
                for x in good_choices
            ]
            for x in self.outside:
                shared = self.both(('outside common', i, j, x), self.rows[i, x], self.rows[j, x])
                for kind in LOW_GOOD:
                    common.append(self.both(('outside common low-good', i, j, x, kind),
                                            shared, self.types[x, kind]))
            for source, chooser in ((i, j), (j, i)):
                chosen = self.rows[chooser, source]
                self.at_most(common, 2, chosen)
                for rank in RANKS:
                    if rank[0] == 10:
                        short = self.both(('directed T ten', source, chooser, rank),
                                          chosen, self.ranks[source, rank])
                        self.at_most(common, 1, short)

    def build_global_twelve(self):
        row = {x: self.variables.id(('maximum twelve', x)) for x in HIGHS}
        widths = {width: self.variables.id(('maximum twelve width', width)) for width in (7, 8, 9)}
        self.exactly(list(widths.values()), 1)
        for x, y in combinations(HIGHS, 2):
            self.clause(-row[x], -row[y], -self.edge(x, y))
        grade = [row[x] for x in MARKS for _ in range(1 + int(x in self.isolates))]
        spokes = [row[x] for x in self.t_vertices]
        for x in self.outside:
            for b, c in GENERAL_TYPES:
                used = self.both(('maximum twelve type', x, b, c), row[x], self.types[x, (b, c)])
                grade.extend([used] * (9 - b))
                spokes.extend([used] * (7 - c))
            self.clause(-widths[7], -row[x])
        if self.isolates:
            self.clause(-widths[7])

        shortage = []
        high_excess = []
        for x in HIGHS:
            contacts = [
                self.both(('maximum twelve crossing', x, y), row[y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            for minimum in range(1, 10):
                flag = self.variables.id(('maximum twelve crosses at least', x, minimum))
                self.at_most(contacts, minimum - 1, -flag)
                self.at_most([-contact for contact in contacts], len(contacts) - minimum, flag)
                if minimum <= 2:
                    shortage.append(self.both(('maximum twelve shortage', x, minimum), -row[x], -flag))
                else:
                    high_excess.append(flag)
        self.at_most(spokes + shortage, 4)
        for width, guard in widths.items():
            self.exactly(list(row.values()), width, guard)
            self.exactly([row[x] for x in MARKS], 4 if width == 7 else 5, guard)
            self.at_most(grade + high_excess, 4 * width - 24, guard)

        for source in self.t_vertices:
            common = [
                self.both(('maximum twelve common low-good', source, x), self.rows[source, x], row[x])
                for x in (*MARKS, *self.t_vertices)
            ]
            for width, width_guard in widths.items():
                directed = self.both(('maximum twelve chooses a T center', source, width),
                                     row[source], width_guard)
                for rank in RANKS:
                    match = self.both(('maximum twelve overlap rank', source, width, rank),
                                      directed, self.ranks[source, rank])
                    self.at_most(common + grade + high_excess, rank[0] - 9 + 4 * width - 24, match)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    cases = tuple((t, u) for t in range(4, 10) for u in (False, True))
    if len(cases) != EXPECTED_PROFILES:
        raise ValueError(f'Unexpected profile count: {len(cases)}')
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)

    for index, (t, u) in enumerate(cases):
        stem = f'five-spoke-t-{index:02}'
        instance = TCenterRows(t, u)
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
                rows = {i: [x for x in HIGHS if instance.rows[i, x] in model] for i in instance.t_vertices}
                raise ValueError(f'{stem} ({t} T, {int(u)} grade-seven marks) survived with edges {edges}, rows {rows}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
