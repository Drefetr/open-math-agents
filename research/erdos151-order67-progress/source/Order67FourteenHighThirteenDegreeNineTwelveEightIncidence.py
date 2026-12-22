"""Necessary bare-low incidence conditions for the twelve-mark degree-nine residues."""

from itertools import combinations
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


HIGHS = tuple(range(14))
A = (0, 1)
LEAVES = tuple(range(2, 14))
EDGES = ((0, 2), (0, 3), (1, 4), (1, 5),
         (6, 7), (8, 9), (10, 11), (12, 13))
ONE_PATH = ((0, 1), (0, 2), (1, 3), (4, 5), (6, 7),
            (8, 9), (10, 11), (12, 13))


def mask(items):
    return sum(1 << i for i in items)


def members(bits):
    return (i for i in HIGHS if bits & (1 << i))


def neighbor_masks(edges):
    return tuple(mask(y if i == x else x for x, y in edges if i in (x, y)) for i in HIGHS)


NEIGHBORS = neighbor_masks(EDGES)
MAXIMUM = mask((2, 3, 4, 5, 6, 8, 10, 12))


def independent_sets(sizes, neighbors=None):
    neighbors = NEIGHBORS if neighbors is None else neighbors
    for size in sizes:
        for vertices in combinations(HIGHS, size):
            value = mask(vertices)
            if all(not neighbors[i] & value for i in vertices):
                yield value


class Incidence:
    def __init__(self, neighbors=None, leaves=None, *, maximum=MAXIMUM):
        self.neighbors = NEIGHBORS if neighbors is None else neighbors
        self.leaves = LEAVES if leaves is None else leaves
        self.maximum = maximum
        self.variables = IDPool()
        self.cnf = []
        self.supports = {i: {} for i in self.leaves}
        self.rows = {}
        self.incident = {i: [] for i in HIGHS}
        self.build_supports()
        self.build_rows()
        self.build_private_vertices()

    def at_most(self, variables, bound, guard=None):
        if len(variables) <= bound:
            return
        clauses = CardEnc.atmost(variables, bound, vpool=self.variables).clauses
        self.cnf.extend(clauses if guard is None else [[-guard, *row] for row in clauses])

    def build_supports(self):
        for support in independent_sets((7,), self.neighbors):
            for i in self.leaves:
                if support & (1 << i) or not support & self.neighbors[i]:
                    continue
                self.supports[i][support] = self.variables.id(("support", i, support))
        for by_support in self.supports.values():
            self.cnf.append(list(by_support.values()))
        for i, j in combinations(self.leaves, 2):
            for first, v in self.supports[i].items():
                for second, w in self.supports[j].items():
                    if (first & (1 << j) or second & (1 << i)) and (first & second).bit_count() > 3:
                        self.cnf.append([-v, -w])

    def build_rows(self):
        excess_in_maximum = []
        for row in independent_sets(range(2, 6), self.neighbors):
            multiplicity = 7 if row == mask(A) else 2
            copies = tuple(self.variables.id(("low", row, k)) for k in range(multiplicity))
            self.rows[row] = copies
            self.cnf.extend([-later, earlier] for earlier, later in zip(copies, copies[1:]))
            for i in members(row):
                self.incident[i].append((row, copies))
            excess = (row & self.maximum).bit_count() - 2
            if excess > 2:
                self.cnf.append([-copies[0]])
            elif excess > 0:
                excess_in_maximum.extend(list(copies) * excess)
        self.at_most(excess_in_maximum, 2)
        for i, rows in self.incident.items():
            self.at_most([v for _, copies in rows for v in copies], 7 if i in A else 8)
        for i, options in self.supports.items():
            for support, opt in options.items():
                low_by_high = {v: [] for v in members(support & ~self.neighbors[i])}
                for row, copies in self.rows.items():
                    contacts = row & support
                    count = contacts.bit_count()
                    if count > 2 or (count == 1 and row & (1 << i)):
                        self.cnf.append([-opt, -copies[0]])
                    elif count == 2 and row & (1 << i):
                        for v in members(contacts):
                            low_by_high[v].extend(copies)
                for candidates in low_by_high.values():
                    self.cnf.append([-opt, *candidates])
                    self.at_most(candidates, 1, opt)
                for j in HIGHS:
                    if support & (1 << j) or i == j:
                        continue
                    remaining = 2 - (self.neighbors[j] & support).bit_count()
                    retained = [v for row, copies in self.incident[i]
                                if row & (1 << j) and not row & support for v in copies]
                    self.at_most(retained, remaining, opt)

    def build_private_vertices(self):
        private = {}
        for i, j in combinations(HIGHS, 2):
            if not (i in self.leaves or j in self.leaves):
                continue
            if self.neighbors[i] & (1 << j) or self.neighbors[i] & self.neighbors[j]:
                continue
            lows = [v for r, copies in self.incident[i] if r & (1 << j) for v in copies]
            self.cnf.append(lows)
            unique = self.variables.id(("one low", i, j))
            several = self.variables.id(("several lows", i, j))
            private[i, j] = unique
            self.cnf.append([unique, several])
            self.cnf.append([-unique, -several])
            self.at_most(lows, 1, unique)
            self.at_most([-v for v in lows], len(lows) - 2, several)
        for i in self.leaves:
            for row, copies in self.incident[i]:
                candidates = [(j, private[key]) for j in members(row ^ (1 << i))
                              if (key := tuple(sorted((i, j)))) in private]
                for options in combinations(candidates, 3):
                    self.cnf.append([-copies[0], *(-v for _, v in options)])
                for (j, v), (k, w) in combinations(candidates, 2):
                    pair = (1 << j) | (1 << k)
                    containing = [opt for support, opt in self.supports[i].items()
                                  if support & pair == pair]
                    self.cnf.append([-copies[0], -v, -w, *containing])


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", nargs="?", choices=("cadical195", "glucose42"), default="cadical195")
    parser.add_argument("--independence", type=int, choices=(12, 13), default=13)
    parser.add_argument("--shape", choices=("two-paths", "one-path"), default="two-paths")
    args = parser.parse_args()
    if args.shape == "one-path" and args.independence != 12:
        parser.error("the four-vertex path is tested at independence twelve")
    neighbors = NEIGHBORS if args.shape == "two-paths" else neighbor_masks(ONE_PATH)
    instance = Incidence(neighbors, maximum=MAXIMUM if args.independence == 13 else 0)
    supports = tuple(len(v) for v in instance.supports.values())
    size = instance.variables.top, len(instance.cnf)
    expected = (624601, 2194429) if args.independence == 13 else (620925, 2185185)
    expected_supports = (16,) * 4 + (60,) * 8
    if args.shape == "one-path":
        expected = (621459, 2166094)
        expected_supports = (32,) * 2 + (48,) * 10
    if supports != expected_supports or size != expected:
        raise ValueError(f"Unexpected support or formula size: {supports}, {size}")
    print("support counts:", supports, flush=True)
    print("variables, clauses:", *size, flush=True)
    start = monotonic()
    with Solver(name=args.solver, bootstrap_with=instance.cnf) as solver:
        if solver.solve():
            raise ValueError(f"{args.solver} found a surviving incidence projection")
    print(args.solver, "UNSAT", round(monotonic() - start, 2), flush=True)


if __name__ == "__main__":
    main()
