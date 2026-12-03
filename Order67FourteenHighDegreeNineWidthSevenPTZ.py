"""Reject the width-seven profile with four (8,7), two (9,6), and one (9,5)."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat


P = (8, 7)
T = (9, 6)
Z = (9, 5)
HIGHS = tuple(range(14))
ROOT = HIGHS[:7]
OUTSIDE = HIGHS[7:]
ROOT_TYPES = (P, P, P, P, T, T, Z)
OUTSIDE_TYPES = tuple(
    (grade, spokes)
    for grade in range(6, 10)
    for spokes in range(min(7, grade - 2) + 1)
    if (grade, spokes) != (9, 7)
)
STEM = "width-seven-ptz-00"
PACKING_FLOOR = {9: 52, 10: 63, 11: 74}
# Order, width, old-low retention, old-high retention, and shared-root cap.
RANKS = {
    P: (
        (9, 3, 6, 1, 1),
        (10, 5, 5, 1, 2),
        (11, 7, 4, 1, 3),
        (11, 6, 4, 1, 3),
        (11, 6, 5, 1, 4),
        (11, 6, 5, 0, 4),
    ),
    T: ((10, 5, 5, 3, 1), (11, 7, 4, 3, 2)),
}


class WidthSevenPTZ(Projection):
    def __init__(self):
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {
            pair: self.variables.id(("edge", *pair)) for pair in combinations(HIGHS, 2)
        }
        self.gains = {}
        self.deficits = {}
        for x in HIGHS:
            kinds = (ROOT_TYPES[x],) if x in ROOT else OUTSIDE_TYPES
            flags = {kind: self.variables.id(("type", x, kind)) for kind in kinds}
            self.exactly(list(flags.values()), 1)
            neighbors = [self.edge(x, y) for y in HIGHS if y != x]
            for (grade, spokes), flag in flags.items():
                self.exactly(neighbors, grade - spokes, flag)
            self.gains[x] = [
                self.any_of(("grade at least", x, cutoff),
                            [flag for (grade, _), flag in flags.items() if grade >= cutoff])
                for cutoff in range(6, 10)
            ]
            self.deficits[x] = [
                self.any_of(("deficit at least", x, cutoff),
                            [flag for (_, spokes), flag in flags.items() if 7 - spokes >= cutoff])
                for cutoff in range(1, 8)
            ]
        for x, y, z in combinations(HIGHS, 3):
            self.clause(-self.edge(x, y), -self.edge(x, z), -self.edge(y, z))
        for x, y in combinations(ROOT, 2):
            self.clause(-self.edge(x, y))
        for x in OUTSIDE:
            self.exactly([self.edge(x, y) for y in ROOT], 2)
        for center, kind in enumerate(ROOT_TYPES):
            if kind in RANKS:
                self.build_row(center, kind)

    def any_of(self, name, literals):
        answer = self.variables.id(name)
        for literal in literals:
            self.clause(-literal, answer)
        self.clause(-answer, *literals)
        return answer

    def threshold(self, name, literals, lower):
        answer = self.variables.id(name)
        self.at_most([-v for v in literals], len(literals) - lower, answer)
        self.at_most(literals, lower - 1, -answer)
        return answer

    def build_row(self, center, kind):
        chosen = [self.variables.id(("chosen", center, x)) for x in HIGHS]
        self.clause(-chosen[center])
        for x, y in combinations(HIGHS, 2):
            self.clause(-chosen[x], -chosen[y], -self.edge(x, y))
        crossings = {
            x: [
                self.both(("chosen neighbor", center, x, y), chosen[y], self.edge(x, y))
                for y in HIGHS if x != y
            ]
            for x in HIGHS
        }
        meets = {
            (x, k): self.threshold(("at least high contacts", center, x, k), crossings[x], k)
            for x in HIGHS if x != center for k in range(1, 8)
        }
        shortage = [
            self.both(("omitted shortage", center, x, k), -chosen[x], -meets[x, k])
            for x in HIGHS if x != center for k in (1, 2)
        ]
        excess = [meets[x, k] for x in HIGHS if x != center for k in range(3, 8)]
        gain = [
            self.both(("chosen grade gain", center, x, k), chosen[x], flag)
            for x in HIGHS for k, flag in enumerate(self.gains[x], start=1)
        ]
        deficit = [
            self.both(("chosen deficit", center, x, k), chosen[x], flag)
            for x in HIGHS for k, flag in enumerate(self.deficits[x], start=1)
        ]
        ranks = [self.variables.id(("rank", center, i)) for i in range(len(RANKS[kind]))]
        self.exactly(ranks, 1)
        for rank, (order, width, retained, old_high, overlap) in zip(ranks, RANKS[kind], strict=True):
            self.exactly(chosen, width, rank)
            self.exactly(crossings[center], old_high, rank)
            floor = PACKING_FLOOR[order]
            centered_floor = floor + retained + old_high - 2
            self.at_most(deficit + shortage, 5 * order + 28 - retained - floor, rank)
            self.at_most(excess + [-v for v in gain], len(gain) + 5 * order - centered_floor, rank)
            self.at_most([chosen[x] for x in ROOT], overlap, rank)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--solver", choices=("gluecard4", "cadical195"), default="gluecard4")
    mode.add_argument("--lrat-dir", type=Path)
    parser.add_argument("--cadical", default="cadical")
    args = parser.parse_args()
    instance = WidthSevenPTZ()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
        write_lrat(instance, args.lrat_dir, STEM, args.cadical)
        print(f"{STEM}: LRAT exported")
        return
    with Solver(name=args.solver) as solver:
        if args.solver == "gluecard4":
            instance.append_native(solver)
        else:
            solver.append_formula(instance.cnf_clauses())
        if solver.solve():
            raise ValueError(f"{STEM} survived")
    print(f"{STEM}: {args.solver} UNSAT")


if __name__ == "__main__":
    main()
