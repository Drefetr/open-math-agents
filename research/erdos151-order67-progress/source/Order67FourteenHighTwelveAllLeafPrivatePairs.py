"""Test three-support families with terminals forced by bare private pairs."""

import argparse
from itertools import combinations

from pysat.card import CardEnc
from pysat.solvers import Solver

from Order67FourteenHighThirteenDegreeNineTwelveEightIncidence import Incidence, members
from Order67FourteenHighTwelveAllLeafSupports import HIGHS, LOW_MASKS, TRANSVERSALS, support_families


MATCHING = tuple(1 << (i ^ 1) for i in HIGHS)


def allows_overlap(i, first, j, second):
    shared = (first & second).bit_count()
    return shared <= 3 or not (first & (1 << j) or second & (1 << i))


class PrivatePairIncidence(Incidence):
    def __init__(self, family):
        self.family = family
        distinct = {support for support in family if support is not None}
        self.allowed_masks = tuple(
            mask for mask in LOW_MASKS
            if all((mask & support).bit_count() <= 2 for support in distinct)
            and all(support is None or not mask & (1 << i) or (mask & support).bit_count() != 1
                    for i, support in enumerate(family))
        )
        super().__init__(MATCHING, HIGHS, maximum=0)

    def at_most(self, variables, bound, guard=None):
        if bound < 0:
            self.cnf.append([] if guard is None else [-guard])
        else:
            super().at_most(variables, bound, guard)

    def require_all_terminals(self):
        """Five missed old lows and a transversal containing the mate give a terminal XII."""
        for i in HIGHS:
            singleton = [self.variables.id(('single', i, k)) for k in range(8)]
            for support in TRANSVERSALS:
                if support & (1 << i):
                    continue
                missed = [v for mask, copies in self.incident[i] if not support & mask for v in copies]
                option = self.supports[i].get(support)
                self.at_most(missed + singleton, 4, None if option is None else -option)

    def build_supports(self):
        for i in HIGHS:
            for support in TRANSVERSALS:
                if support & (1 << i):
                    continue
                if any(
                    not allows_overlap(i, support, j, row)
                    for j, row in enumerate(self.family) if j != i and row is not None
                ):
                    continue
                covered = 0
                for mask in self.allowed_masks:
                    if mask & (1 << i) and (mask & support).bit_count() == 2:
                        covered |= mask & support
                if support & ~self.neighbors[i] & ~covered:
                    continue
                self.supports[i][support] = self.variables.id(("support", i, support))
            if self.family[i] is None:
                self.cnf.append(list(self.supports[i].values()))
            else:
                fixed = self.supports[i].get(self.family[i])
                self.cnf.append([] if fixed is None else [fixed])
        for i, j in combinations(HIGHS, 2):
            for first, v in self.supports[i].items():
                for second, w in self.supports[j].items():
                    if not allows_overlap(i, first, j, second):
                        self.cnf.append([-v, -w])

    def build_rows(self):
        for mask in self.allowed_masks:
            variable = self.variables.id(("low", mask))
            self.rows[mask] = (variable,)
            for i in members(mask):
                self.incident[i].append((mask, (variable,)))
        singleton = {
            i: [self.variables.id(("single", i, k)) for k in range(8)] for i in HIGHS
        }
        self.at_most([v for row in self.rows.values() for v in row] +
                     [v for row in singleton.values() for v in row], 53)
        for i in HIGHS:
            incident = [row[0] for _, row in self.incident[i]] + singleton[i]
            self.cnf.extend(CardEnc.equals(incident, 8, vpool=self.variables).clauses)
            for support in TRANSVERSALS:
                if support & (1 << i):
                    continue
                missed = [row[0] for mask, row in self.incident[i] if not support & mask]
                self.at_most(missed + singleton[i], 5)
        for i, options in self.supports.items():
            for support, option in options.items():
                witnesses = {v: [] for v in members(support & ~self.neighbors[i])}
                for mask, (var,) in self.rows.items():
                    hits = mask & support
                    count = hits.bit_count()
                    if count > 2 or count == 1 and mask & (1 << i):
                        self.cnf.append([-option, -var])
                    elif count == 2 and mask & (1 << i):
                        for v in members(hits):
                            witnesses[v].append(var)
                for candidates in witnesses.values():
                    self.cnf.append([-option, *candidates])
                    self.at_most(candidates, 1, option)
                for j in HIGHS:
                    if j == i or support & (1 << j):
                        continue
                    retained = [v for mask, (v,) in self.incident[i]
                                if mask & (1 << j) and not mask & support]
                    self.at_most(retained, 1, option)


def replay(backend):
    survivors = []
    for index, family in enumerate(support_families((3, 3, 1))):
        model = PrivatePairIncidence(family)
        with Solver(name=backend, bootstrap_with=model.cnf) as solver:
            if solver.solve():
                survivors.append(index)
    if survivors != [30, 31]:
        raise ValueError(f"Unexpected surviving three-support families: {survivors}")
    print(backend, "UNSAT in 30 families, feasible incidence in families 30 and 31", flush=True)


def unrestricted(backend):
    first_support = (1 << 1) | sum(1 << i for i in range(2, 14, 2))
    model = PrivatePairIncidence((first_support,) + (None,) * 13)
    with Solver(name=backend, bootstrap_with=model.cnf) as solver:
        if not solver.solve():
            raise ValueError(f"{backend} rejected the unrestricted incidence projection")
    print(backend, "SAT with unrestricted support choices", flush=True)


def residual_replay(backend):
    # Exchanging the two three-pair groups identifies the two survivors.
    family = tuple(support_families((3, 3, 1)))[30]
    model = PrivatePairIncidence(family)
    incidence = list(model.rows.items())
    incidence.extend(
        (1 << v, tuple(model.variables.id(("single", v, i)) for i in range(8))) for v in HIGHS
    )
    bounds = {}
    for support in TRANSVERSALS:
        bounds[support] = 31
        for v in HIGHS:
            if support & (1 << v):
                bounds[support ^ (1 << v)] = 26
    for support, minimum in bounds.items():
        contacted = [var for mask, row in incidence if mask & support for var in row]
        model.cnf.extend(CardEnc.atleast(contacted, minimum, vpool=model.variables).clauses)
    size = model.variables.top, len(model.cnf), len(bounds)
    if size != (2668009, 5272593, 576):
        raise ValueError(f"Unexpected residual formula: {size}")
    print("variables, clauses, residual bounds:", *size, flush=True)
    with Solver(name=backend, bootstrap_with=model.cnf) as solver:
        model.cnf.clear()
        if solver.solve():
            raise ValueError(f"{backend} found a surviving incidence projection")
    print(backend, "UNSAT with the six- and seven-high residual bounds", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", choices=("cadical195", "glucose42"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--unrestricted", action="store_true")
    modes.add_argument("--residual-bounds", action="store_true")
    args = parser.parse_args()
    if args.unrestricted:
        unrestricted(args.solver)
    elif args.residual_bounds:
        residual_replay(args.solver)
    else:
        replay(args.solver)
