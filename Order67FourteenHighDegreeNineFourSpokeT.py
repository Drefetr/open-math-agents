"""Replay the width-eight case with exactly four seven-spoke marks and a T."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
MARKS = HIGHS[:4]
OUTSIDE = HIGHS[4:]
OUTSIDE_TYPES = tuple(
    (grade, spokes) for grade in range(6, 10) for spokes in range(7)
    if (grade, spokes) != (9, 6)
)
WRITTEN_PROFILE = (10, 0)


class TCenterRows(Projection):
    def __init__(self, t_count, u_count):
        self.t = OUTSIDE[:t_count]
        self.other = OUTSIDE[t_count:]
        self.u = MARKS[:u_count]
        self.p = MARKS[u_count:]
        self.fixed_types = {
            **dict.fromkeys(self.u, (7, 7)),
            **dict.fromkeys(self.p, (8, 7)),
            **dict.fromkeys(self.t, (9, 6)),
        }
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {pair: self.variables.id(('edge', *pair)) for pair in combinations(HIGHS, 2)}
        self.types = {
            (x, kind): self.variables.id(('type', x, kind))
            for x in self.other for kind in OUTSIDE_TYPES
        }
        self.rows = {
            center: {x: self.variables.id(('T chosen', center, x)) for x in HIGHS}
            for center in self.t
        }
        self.eleven = {x: self.variables.id(('T eleven', x)) for x in self.t}
        self.global_row = {x: self.variables.id(('global chosen', x)) for x in HIGHS}
        self.raw_cost = {}
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, (b, c) in self.fixed_types.items():
            self.exactly(self.neighbors(x), b - c)
        for x in self.other:
            self.at_most(self.neighbors(x), 9)
            self.exactly([self.types[x, kind] for kind in OUTSIDE_TYPES], 1)
            for b, c in OUTSIDE_TYPES:
                self.exactly(self.neighbors(x), b - c, self.types[x, (b, c)])
        self.ninth = {
            x: self.any_of(('grade nine', x), [
                self.types[x, kind] for kind in OUTSIDE_TYPES if kind[0] == 9
            ])
            for x in self.other
        }
        self.at_most([-v for v in self.ninth.values()], len(self.other) - max(0, 5 - t_count))
        self.good = {
            x: self.any_of(('low-good', x), [
                self.types[x, kind] for kind in ((9, 5), (8, 6))
            ])
            for x in self.other
        }
        for center in self.t:
            self.build_t_row(center)
        self.build_global_row()
        self.build_overlap()
        self.symmetry()

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def any_of(self, name, options):
        flag = self.variables.id(name)
        self.clause(-flag, *options)
        for option in options:
            self.clause(flag, -option)
        return flag

    def independent(self, row):
        for (x, y), edge in self.edges.items():
            self.clause(-row[x], -row[y], -edge)

    def contacts(self, name, row, x):
        return [
            self.both(('crossing', name, x, y), row[y], self.edge(x, y))
            for y in HIGHS if y != x
        ]

    def threshold(self, name, contacts, minimum):
        flag = self.variables.id(name)
        self.at_most(contacts, minimum - 1, -flag)
        self.at_most([-v for v in contacts], len(contacts) - minimum, flag)
        return flag

    def selected_type_costs(self, name, row, deficit):
        grade_cost = []
        spoke_cost = []
        for x, (b, c) in self.fixed_types.items():
            grade_cost.extend([row[x]] * (9 - b))
            if deficit:
                spoke_cost.extend([row[x]] * (7 - c))
        for x in self.other:
            for axis, weights, costs in (
                ('grade', range(1, 4), grade_cost),
                ('spokes', range(1, 8) if deficit else (), spoke_cost),
            ):
                for weight in weights:
                    if axis == 'grade':
                        qualifies = [kind for kind in OUTSIDE_TYPES if 9 - kind[0] >= weight]
                    else:
                        qualifies = [kind for kind in OUTSIDE_TYPES if 7 - kind[1] >= weight]
                    if len(qualifies) == len(OUTSIDE_TYPES):
                        costs.append(row[x])
                        continue
                    flag = self.any_of((axis, x, weight), [self.types[x, k] for k in qualifies])
                    costs.append(self.both(('selected cost', name, axis, x, weight), row[x], flag))
        return grade_cost, spoke_cost

    def rank_costs(self, name, row, center, max_cross):
        shortage = []
        extras = []
        for x in HIGHS:
            if x == center:
                continue
            contacts = self.contacts(name, row, x)
            crossing_limit = min(max_cross, self.fixed_types.get(x, (9, 0))[0]
                                 - self.fixed_types.get(x, (9, 0))[1])
            self.at_most(contacts, crossing_limit)
            for minimum in range(1, max(2, crossing_limit) + 1):
                flag = self.threshold(('crossing count', name, x, minimum), contacts, minimum)
                if minimum <= 2:
                    shortage.append(self.both(('shortage', name, x, minimum), -row[x], -flag))
                else:
                    extras.append(flag)
        return shortage, extras

    def build_t_row(self, center):
        row = self.rows[center]
        eleven = self.eleven[center]
        self.clause(-row[center])
        self.independent(row)
        for x in HIGHS:
            if x != center:
                self.clause(-self.edge(center, x), row[x])
        grade, deficit = self.selected_type_costs(center, row, True)
        shortage, extras = self.rank_costs(center, row, center, 3)
        self.raw_cost[center] = grade + extras
        self.exactly(list(row.values()), 5, -eleven)
        self.exactly(list(row.values()), 7, eleven)
        self.at_most(self.raw_cost[center], 1, -eleven)
        self.at_most(self.raw_cost[center], 4, eleven)
        self.at_most(deficit + shortage, 10, -eleven)
        self.at_most(deficit + shortage, 5, eleven)
        self.at_most([row[x] for x in MARKS], 1, -eleven)
        self.at_most([-row[x] for x in MARKS], 1, eleven)
        self.at_most([-row[x] for x in self.t], len(self.t) - 1, eleven)

    def build_global_row(self):
        row = self.global_row
        self.independent(row)
        for x in MARKS:
            self.clause(row[x])
        for x in self.other:
            self.clause(-row[x], *(self.types[x, k] for k in OUTSIDE_TYPES if k[1] == 6))
        self.exactly([row[x] for x in OUTSIDE], 4)
        grade, _ = self.selected_type_costs('global', row, False)
        shortage, extras = self.rank_costs('global', row, None, 6)
        self.at_most(shortage, 0)
        self.exactly(grade + extras, 8)

    def common(self, name, row, other_row):
        common = [
            self.both(('shared known low-good', name, x), row[x], other_row[x])
            for x in (*self.p, *self.t)
        ]
        for x in self.other:
            shared = self.both(('shared outside', name, x), row[x], other_row[x])
            common.append(self.both(('shared outside low-good', name, x), shared, self.good[x]))
        return common

    def build_overlap(self):
        for i, j in combinations(self.t, 2):
            common = self.common((i, j), self.rows[i], self.rows[j])
            for source, receiver in ((i, j), (j, i)):
                for src_eleven in (False, True):
                    src_rank = self.eleven[source] * (1 if src_eleven else -1)
                    activates = self.both(('overlap chooses source', source, receiver, src_eleven),
                                          self.rows[receiver][source], src_rank)
                    for rec_eleven in (False, True):
                        rec_rank = self.eleven[receiver] * (1 if rec_eleven else -1)
                        guard = self.both(
                            ('overlap ranks', source, receiver, src_eleven, rec_eleven),
                            activates, rec_rank,
                        )
                        moves = 2 if src_eleven else 1
                        raw = 4 if rec_eleven else 1
                        self.at_most(common + self.raw_cost[receiver], moves + raw, guard)
        for x in self.t:
            common = self.common(('global', x), self.rows[x], self.global_row)
            self.at_most(common, 2, self.global_row[x])
            guard = self.both(('global chooses ten center', x), self.global_row[x], -self.eleven[x])
            self.at_most(common, 1, guard)

    def symmetry(self):
        root = self.t[0]
        for group in (self.p, self.t[1:], self.other):
            for x, y in zip(group, group[1:]):
                left = [self.global_row[x], self.rows[root][x], self.edge(root, x)]
                right = [self.global_row[y], self.rows[root][y], self.edge(root, y)]
                self.order_pair(('root column order', x), left, right)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write formulas and LRAT proofs for computed exclusions.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()

    profiles = tuple((t, u) for t in range(1, 11) for u in range(5))
    computed_profiles = tuple(profile for profile in profiles if profile != WRITTEN_PROFILE)
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
        for index, (t, u) in enumerate(computed_profiles):
            stem = f'four-spoke-t-{index:02}'
            write_lrat(TCenterRows(t, u), args.lrat_dir, stem, args.cadical)
            print(f'{stem} (T={t}, U={u}): wrote LRAT certificate', flush=True)
        return

    for t, u in profiles:
        instance = TCenterRows(t, u)
        with Solver(name=args.solver) as solver:
            if args.solver == 'cadical195':
                solver.append_formula(instance.cnf_clauses())
            else:
                instance.append_native(solver)
            satisfiable = solver.solve()
        expected = (t, u) == WRITTEN_PROFILE
        if satisfiable != expected:
            raise ValueError(f'Unexpected solver result at T={t}, U={u}: SAT={satisfiable}')
        result = 'SAT in the high projection, excluded by the private-fiber argument' if expected else 'UNSAT'
        print(f'T={t}, U={u}: {args.solver} {result}', flush=True)


if __name__ == '__main__':
    main()
