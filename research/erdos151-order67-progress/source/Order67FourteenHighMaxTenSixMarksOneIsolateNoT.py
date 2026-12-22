"""Replay six eight-spoke marks with one isolate and no (10,7) high."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


HIGHS = tuple(range(14))
ISOLATE = 0
LEAVES = HIGHS[1:6]
OUTSIDE = HIGHS[6:]
TYPES = tuple((b, c) for b in range(6, 11) for c in range(min(7, b) + 1))
LOW_GOOD = ((9, 7), (10, 6), (10, 7), (10, 5))
MARK_TYPES = {ISOLATE: (8, 8)} | dict.fromkeys(LEAVES, (9, 8))


class OneIsolateNoTProjection(Projection):
    def __init__(self, pairs):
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
        self.build_graph(pairs)
        for x in LEAVES:
            self.build_leaf(x)
        if pairs == 0:
            for x in OUTSIDE:
                self.build_d(x)
        self.build_overlap()
        self.order_columns()

    def any_of(self, name, literals):
        flag = self.variables.id(name)
        self.clause(-flag, *literals)
        for literal in literals:
            self.clause(flag, -literal)
        return flag

    def neighbors(self, x):
        return [self.edge(x, y) for y in HIGHS if x != y]

    def build_graph(self, pairs):
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, (b, c) in MARK_TYPES.items():
            self.exactly(self.neighbors(x), b - c)
        self.exactly([self.edge(x, y) for x, y in combinations(LEAVES, 2)], pairs)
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
            self.clause(-self.types[x, 10, 7])
        self.clause(*tens)

    def weighted(self, center, row, axis, amount):
        total = [row[x] for x, kind in MARK_TYPES.items() for _ in range(amount(kind))]
        for x in OUTSIDE:
            for level in range(1, max(map(amount, TYPES)) + 1):
                options = tuple(kind for kind in TYPES if amount(kind) >= level)
                if len(options) == len(TYPES):
                    total.append(row[x])
                    continue
                key = (x, axis, level)
                if key not in self.thresholds:
                    self.thresholds[key] = self.any_of(
                        ('type threshold', *key), [self.types[x, b, c] for b, c in options]
                    )
                total.append(self.both(('selected threshold', center, *key), row[x], self.thresholds[key]))
        return total

    def crossings(self, center, row, limit):
        shortage = []
        excess = []
        for x in HIGHS:
            if x == center:
                continue
            contacts = [
                self.both(('crossing', center, x, y), row[y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.at_most(contacts, limit)
            local_limit = MARK_TYPES[x][0] - MARK_TYPES[x][1] if x in MARK_TYPES else limit
            for minimum in range(1, max(2, local_limit) + 1):
                flag = self.variables.id(('at least crossings', center, x, minimum))
                self.at_most(contacts, minimum - 1, -flag)
                self.at_most([-v for v in contacts], len(contacts) - minimum, flag)
                if minimum <= 2:
                    shortage.append(self.both(('shortage', center, x, minimum), -row[x], -flag))
                else:
                    excess.append(flag)
        return shortage, excess

    def forbid_center_and_edges(self, center, row):
        self.clause(-row[center])
        for (x, y), edge in self.edges.items():
            self.clause(-row[x], -row[y], -edge)

    def build_leaf(self, center):
        row = self.rows[center]
        self.forbid_center_and_edges(center, row)
        for x in HIGHS:
            if x != center:
                self.clause(-self.edge(center, x), row[x])
        domain = tuple((b, c) for b, c in TYPES if b >= 7 and c >= 3)
        for x in OUTSIDE:
            self.clause(-row[x], *(self.types[x, b, c] for b, c in domain))
        self.exactly(list(row.values()), 7)
        grade = self.weighted(center, row, 'grade deficit', lambda k: 10 - k[0])
        delta = self.weighted(center, row, 'spoke deficit', lambda k: 8 - k[1])
        shortage, excess = self.crossings(center, row, 5)
        self.raw[center] = grade + excess
        self.ranks[center] = [(None, 3, 7)]
        self.at_most(self.raw[center], 7)
        self.refine_leaf(center, row)
        self.at_most(delta + shortage, 6)

    def refine_leaf(self, center, row):
        peers = [row[x] for x in LEAVES if x != center]
        isolate = row[ISOLATE]
        self.exactly(peers, 4, -isolate)
        self.at_most([-v for v in peers], 1, isolate)
        complete = -self.any_of(('omits a peer leaf', center), [-v for v in peers])
        rank_b = self.both(('one isolate and three leaves', center), isolate, -complete)
        tight = self.variables.id(('no off-center raw capacity for low excess', center))
        cost = self.raw[center]
        self.at_most(cost, 6, -tight)
        self.at_most([-v for v in cost], len(cost) - 7, tight)
        self.at_most([-v for v in cost], len(cost) - 6)
        # Only the profile with one isolate and four peers can allow low excess.
        self.clause(isolate, tight)
        self.clause(-rank_b, tight)
        self.tight_leaf_flags[center] = tight
        a_types = ((8, 7), (9, 6), (9, 7), (10, 6))
        for x in OUTSIDE:
            self.clause(isolate, -row[x], *(self.types[x, b, c] for b, c in a_types))
            self.clause(-rank_b, -row[x], *(self.types[x, b, c] for b, c in (*a_types, (10, 5))))

    def build_d(self, center):
        row = self.rows[center]
        active = self.types[center, 10, 6]
        self.forbid_center_and_edges(center, row)
        for x in HIGHS:
            self.clause(-row[x], active)
        retained = [
            self.both(('retained D high', center, x), row[x], self.edge(center, x))
            for x in HIGHS if x != center
        ]
        grade = self.weighted(center, row, 'grade deficit', lambda k: 10 - k[0])
        delta = self.weighted(center, row, 'spoke deficit', lambda k: 8 - k[1])
        shortage, excess = self.crossings(center, row, 8)
        self.raw[center] = grade + excess
        self.ranks[center] = []
        # Width seven may drop an old high, so bound its source overlap by the
        # total number of new highs. The other rows use only low-pair swaps.
        for width, moves, budget, cap, old_highs in ((6, 1, 4, 10, 4), (7, 4, 5, 7, 3), (8, 2, 10, 8, 4)):
            rank = self.variables.id(('D width', center, width))
            self.clause(-rank, active)
            self.exactly(list(row.values()), width, rank)
            self.at_most([-flag for flag in retained], len(retained) - old_highs, rank)
            self.at_most(self.raw[center], budget, rank)
            self.at_most(delta + shortage, cap, rank)
            if width in (6, 7):
                self.exactly(self.raw[center], budget, rank)
                self.exact_receivers.add((center, rank))
            if width == 7:
                self.clause(-rank, -row[ISOLATE])
                for x in LEAVES:
                    self.clause(-rank, row[x])
            self.ranks[center].append((rank, moves, budget))
        flags = [rank for rank, _, _ in self.ranks[center]]
        self.clause(-active, *flags)
        self.at_most(flags, 1)

    def build_overlap(self):
        for first, second in combinations(self.raw, 2):
            common = []
            for x in HIGHS:
                flag = self.both(('shared', first, second, x), self.rows[first][x], self.rows[second][x])
                if x in OUTSIDE:
                    flag = self.both(('shared low-good', first, second, x), flag, self.good[x])
                common.append(flag)
            for source, receiver in ((first, second), (second, first)):
                for source_rank, moves, _ in self.ranks[source]:
                    for receiver_rank, _, budget in self.ranks[receiver]:
                        key = source, receiver, source_rank, receiver_rank
                        guard = self.rows[receiver][source]
                        if source_rank is not None:
                            guard = self.both(('overlap source rank', *key), guard, source_rank)
                        if receiver_rank is not None:
                            guard = self.both(('overlap receiver rank', *key), guard, receiver_rank)
                        if (receiver, receiver_rank) in self.exact_receivers:
                            self.at_most(common, moves, guard)
                        elif receiver in self.tight_leaf_flags:
                            self.at_most(common + [self.tight_leaf_flags[receiver]], moves + 1, guard)
                        else:
                            self.at_most(common + self.raw[receiver], moves + budget, guard)

    def order_columns(self):
        root = LEAVES[0]
        for group in (LEAVES[1:], OUTSIDE):
            for x, y in zip(group, group[1:]):
                self.order_pair(('root columns', x),
                                [self.rows[root][x], self.edge(root, x)],
                                [self.rows[root][y], self.edge(root, y)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write formulas and LRAT proofs for the two profiles.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for pairs in range(2):
        instance = OneIsolateNoTProjection(pairs)
        stem = f'six-marks-one-isolate-no-t-{pairs:02}'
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
