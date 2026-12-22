"""Source-only terminal and low-incidence replay for four isolated eight-spoke highs."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json
from math import prod
from typing import NamedTuple

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighMaxTenFourIsolates import (
    HighProjection, ISOLATE_COUNT, ROOT, SIZE, exact_lows, high_caps, rooted_graphs,
)
from Order67FourteenHighSixXSevenUsedGradeTen import mask
from Order67TerminalScreen import FLOOR, vertices


ISOLATES = tuple(range(SIZE, SIZE + ISOLATE_COUNT))
ISOLATE_MASK = mask(ISOLATES)
HIGH_COUNT = SIZE + ISOLATE_COUNT
FULL = (1 << HIGH_COUNT) - 1
MAXIMUM = -1
EXPECTED_UPPER = {
    12: {'roots': 21411, 'global': 21408, 'isolated': 20254, 'marked': 4066,
         'refined': 65, 'potential-labels': 16744805},
    13: {'roots': 20649, 'global': 9330, 'isolated': 8672, 'marked': 1882,
         'refined': 27, 'potential-labels': 6763520},
}
EXPECTED_EXACT = {
    12: {'ignored-root': 1, 'refined': 64, 'nodes': 13679, 'local': 290,
         'ordinary': 290, 'pairwise': 3},
    13: {'refined': 27, 'nodes': 5010, 'local': 135, 'ordinary': 135, 'pairwise': 3},
}
FORMULA_SIZES = ((554505, 1164617, 375), (478801, 999532, 362), (646433, 1352914, 376))


class Choice(NamedTuple):
    support: int
    allowance: int
    moves: int
    swapped: int


@cache
def isolate_sets(mark, count):
    return tuple(mask(group) for group in combinations(tuple(v for v in ISOLATES if v != mark), count))


def terminal_domains(shape, lows, grades):
    sums = shape.sums(lows)
    pure_ten = mask(i for i, b in enumerate(grades) if b == 10)
    pure_nine = mask(i for i, (b, c) in enumerate(zip(grades, lows)) if (b, c) == (9, 7))
    for mark in (MAXIMUM, *range(HIGH_COUNT)):
        if mark == MAXIMUM:
            grade, degree, old, patterns = shape.order, 0, 0, shape.global_options
        elif mark < SIZE:
            grade, degree = grades[mark], shape.degrees[mark]
            if grade < 7:
                continue
            old, patterns = shape.adj[mark], shape.patterns(mark, lows[mark])
        else:
            grade, degree, old, patterns = 8, 0, 0, shape.isolated_options
        rows = set()
        for option in shape.available(patterns, sums):
            base_grade = 5 * option.n + sum(shape.degrees[v] - 5 for v in vertices(option.support)) + 3 * option.z
            known_excess = option.raw_floor + base_grade - FLOOR[option.n]
            charge = 4 * (option.support & pure_ten).bit_count() + 5 * (option.support & pure_nine).bit_count()
            ordinary = 17 * option.n - 134 - charge - known_excess
            allowance = min(sums[option.support] - option.raw_floor, ordinary)
            if allowance < 0:
                continue
            moves = option.n - grade
            count = option.support.bit_count() + option.z
            all_low_swaps = mark != MAXIMUM and count == degree + 2 * moves
            for extra in isolate_sets(mark, option.z):
                support = option.support | extra
                rows.add(Choice(support, allowance, moves, support & ~old if all_low_swaps else 0))
        yield mark, tuple(sorted(rows))


def compatible(i, left, j, right, good):
    return ((j == MAXIMUM or not left.support & (1 << j)
             or (left.support & right.swapped & good).bit_count() <= right.moves + left.allowance)
            and (i == MAXIMUM or not right.support & (1 << i)
                 or (right.support & left.swapped & good).bit_count() <= left.moves + right.allowance))


def supported_domains(domains, good):
    if not all(domains.values()):
        return {}
    while True:
        revised = {}
        for i, choices in domains.items():
            viable = tuple(left for left in choices if all(
                any(compatible(i, left, j, right, good) for right in options)
                for j, options in domains.items() if j != i))
            if not viable:
                return {}
            revised[i] = viable
        if revised == domains:
            return domains
        domains = revised


def projection(adj, order, top_degree):
    caps = high_caps(tuple(row.bit_count() for row in adj), top_degree)
    shape = HighProjection(adj, order, isolate_count=ISOLATE_COUNT, upper_lows=caps)
    if order == 13:
        shape.global_options = tuple(row for row in shape.global_options if row.support.bit_count() + row.z >= 9)
    return shape


def rooted_domains(order, counts):
    top_degree = 6 if order == 12 else 5
    for degree in range(4, top_degree + 1):
        for adj in rooted_graphs(degree):
            counts['roots'] += 1
            shape = projection(adj, order, top_degree)
            top = shape.sums(shape.caps)
            if shape.possible(shape.global_options, top):
                counts['global'] += 1
                if shape.possible(shape.isolated_options, top):
                    counts['isolated'] += 1
                    if shape.possible(shape.patterns(ROOT, shape.caps[ROOT]), top):
                        counts['marked'] += 1
                        domains = shape.refine(ROOT, forbidden_type=None)
                        if domains:
                            counts['refined'] += 1
                            counts['potential-labels'] += prod(map(len, domains))
                            yield adj, domains
            HighProjection.patterns.cache_clear()


def exact_residues(order, upper, exact, progress):
    for adj, domains in rooted_domains(order, upper):
        shape = projection(adj, order, 5)
        clipped = tuple(tuple(c for c in domain if c <= cap) for domain, cap in zip(domains, shape.caps))
        if not all(clipped):
            exact['ignored-root'] += 1
            continue
        exact['refined'] += 1
        for lows in exact_lows(shape, clipped, exact):
            grades = tuple(h + c for h, c in zip(shape.degrees, lows))
            choices = dict(terminal_domains(shape, lows, grades))
            if not all(choices.values()):
                continue
            exact['ordinary'] += 1
            good = ISOLATE_MASK | mask(i for i, (b, c) in enumerate(zip(grades, lows))
                                      if b == 10 or (b == 9 and c >= 6))
            remaining = supported_domains(choices, good)
            if remaining:
                exact['pairwise'] += 1
                del remaining[MAXIMUM]
                yield adj, lows, good, remaining
        if progress and exact['refined'] % 5 == 0:
            print(json.dumps({'upper': dict(upper), 'exact': dict(exact)}, sort_keys=True), flush=True)


class Formula:
    def __init__(self, adj, lows, good, domains, *, isolate_count=ISOLATE_COUNT):
        self.high = adj + (0,) * isolate_count
        self.low = lows + (8,) * isolate_count
        if good != FULL:
            raise ValueError(f'Non-low-good high in incidence residue: {adj}, lows {lows}')
        self.domains = domains
        self.ids = IDPool()
        self.clauses = []
        self.low_copies = {}
        self.gates = {}

    def add(self, literals, active=0):
        self.clauses.append([-active, *literals] if active else list(literals))

    def atmost(self, values, bound, active=0):
        values = tuple(values)
        if bound < 0:
            self.add((), active)
        elif bound == 0:
            for value in values:
                self.add((-value,), active)
        elif bound < len(values):
            if active:
                key = values, bound
                gate = self.gates.get(key)
                if gate is None:
                    gate = self.ids.id(('gate', len(self.gates)))
                    self.gates[key] = gate
                    for clause in CardEnc.atmost(values, bound, vpool=self.ids).clauses:
                        self.add(clause, gate)
                self.add((gate,), active)
                return
            for clause in CardEnc.atmost(values, bound, vpool=self.ids).clauses:
                self.add(clause, active)

    def atleast(self, values, bound, active=0):
        values = tuple(values)
        if bound > 0:
            self.atmost((-value for value in values), len(values) - bound, active)

    def equals(self, values, total, active=0):
        values = tuple(values)
        self.atmost(values, total, active)
        self.atleast(values, total, active)

    def mask_fits(self, m, mark, row):
        support, allowance, _, swapped = row
        if (m & support).bit_count() > 2 + allowance:
            return False
        if swapped and m & 1 << mark:
            return (m & support).bit_count() != 1
        return True

    def copy_bound(self, m, mark, row, bound):
        if not self.mask_fits(m, mark, row):
            return 0
        support, allowance, moves, swapped = row
        contacts = (m & support).bit_count()
        if contacts > 2:
            bound = min(bound, allowance // (contacts - 2))
        if swapped and m & (1 << mark):
            if contacts:
                return min(bound, moves)
            for outsider in vertices(m & ~(1 << mark)):
                crossings = (self.high[outsider] & support).bit_count()
                bound = min(bound, max(0, 2 - crossings) + allowance)
        return bound

    def add_lows(self):
        for size in range(1, 6):
            for group in combinations(range(HIGH_COUNT), size):
                m = mask(group)
                if any(self.high[v] & m for v in group):
                    continue
                bound = min(self.low[v] for v in group)
                for mark, choices in self.domains.items():
                    bound = min(bound, max(self.copy_bound(m, mark, row, bound) for row in choices))
                    if not bound:
                        break
                copies = tuple(self.ids.id(('low', m, i)) for i in range(bound))
                if not copies:
                    continue
                self.low_copies[m] = copies
                for earlier, later in zip(copies, copies[1:]):
                    self.add((-later, earlier))
        for v, count in enumerate(self.low):
            self.equals((x for m, copies in self.low_copies.items() if m & 1 << v for x in copies), count)
        self.atmost((x for copies in self.low_copies.values() for x in copies), 53)

    def add_rows(self):
        for mark, choices in self.domains.items():
            active_rows = []
            for row in choices:
                active = self.ids.id(('row', mark, row))
                active_rows.append(active)
                support, allowance, moves, swapped = row
                excess_copies = []
                for m, counts in self.low_copies.items():
                    if not self.mask_fits(m, mark, row):
                        self.add((-counts[0],), active)
                        continue
                    unit = (m & support).bit_count() - 2
                    if unit > 0:
                        excess_copies.extend(x for x in counts[:allowance // unit] for _ in range(unit))
                        if len(counts) > allowance // unit:
                            self.add((-counts[allowance // unit],), active)
                self.atmost(excess_copies, allowance, active)
                if not swapped:
                    continue
                original_hits = [x for m, counts in self.low_copies.items()
                                 if m & (1 << mark) and m & support for x in counts]
                self.equals(original_hits, moves, active)
                for entrant in vertices(swapped):
                    need = (1 << mark) | (1 << entrant)
                    self.add((counts[0] for m, counts in self.low_copies.items() if m & need == need), active)
                for outsider in vertices(FULL & ~(support | (1 << mark))):
                    crossings = (self.high[outsider] & support).bit_count()
                    allowed = max(0, 2 - crossings) + allowance
                    both = (1 << outsider) | (1 << mark)
                    disjoint = tuple(x for m, counts in self.low_copies.items()
                                     if m & both == both and not m & support for x in counts)
                    self.atmost(disjoint, allowed, active)
            self.equals(active_rows, 1)

    def add_pure_high_domination(self):
        """Use exact selected lows in saturated rows with all highs pure."""
        for mark, choices in self.domains.items():
            if mark == MAXIMUM:
                continue
            for row in choices:
                support, _, _, swapped = row
                if not swapped:
                    continue
                active = self.ids.id(('row', mark, row))
                retained = {m: copies for m, copies in self.low_copies.items()
                            if m & (1 << mark) and not m & support}
                slots = defaultdict(list)
                for outsider in vertices(FULL & ~(support | (1 << mark))):
                    crosses = self.high[outsider] & support
                    if crosses.bit_count() >= 2:
                        continue
                    meets = tuple(copies[0] for m, copies in retained.items() if m & (1 << outsider))
                    if crosses:
                        slots[crosses].append((0, meets))
                    else:
                        self.add(meets, active)
                for m, copies in self.low_copies.items():
                    crosses = m & support
                    if m in retained or crosses.bit_count() >= 2:
                        continue
                    # Lows sharing a bare high neighbor cannot be ordinarily adjacent.
                    meets = tuple(other[0] for mask, other in retained.items() if not mask & m)
                    if crosses:
                        slots[crosses].extend((-x, meets) for x in copies)
                    else:
                        self.add((-copies[0], *meets), active)

                for anchor, candidates in slots.items():
                    if len(candidates) < 2:
                        continue
                    private = []
                    for i, (absent, meets) in enumerate(candidates):
                        indicator = self.ids.id(('forced private', mark, row, anchor, i))
                        private.append(indicator)
                        antecedent = (absent,) if absent else ()
                        self.add((*antecedent, *meets, indicator), active)
                    self.atmost(private, 1, active)

    def solve(self, method, *, pure_highs=False):
        self.add_lows()
        self.add_rows()
        if pure_highs:
            self.add_pure_high_domination()
        with Solver(name=method, bootstrap_with=self.clauses) as solver:
            return solver.solve()


def replay(order, solver, progress=False):
    upper, exact = Counter(), Counter()
    residues = tuple(exact_residues(order, upper, exact, progress))
    if dict(upper) != EXPECTED_UPPER[order] or dict(exact) != EXPECTED_EXACT[order]:
        raise ValueError(f'Unexpected projection census: {dict(upper)}, {dict(exact)}')
    if len(residues) != len(FORMULA_SIZES):
        raise ValueError(f'Unexpected number of low-incidence formulas: {len(residues)}')
    for case, (data, expected) in enumerate(zip(residues, FORMULA_SIZES)):
        formula = Formula(*data)
        satisfiable = formula.solve(solver)
        actual = formula.ids.top, len(formula.clauses), len(formula.low_copies)
        if actual != expected or satisfiable:
            raise ValueError(f'Unexpected formula {case}: {actual}, SAT={satisfiable}')
        print(json.dumps({'case': case, 'variables': actual[0], 'clauses': actual[1],
                          'masks': actual[2], 'satisfiable': satisfiable}), flush=True)
    return {'upper': dict(upper), 'exact': dict(exact), 'unsat': len(residues)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int, choices=tuple(EXPECTED_UPPER))
    parser.add_argument('solver', choices=('cadical195', 'glucose42'))
    parser.add_argument('--progress', action='store_true')
    args = parser.parse_args()
    print(json.dumps(replay(args.order, args.solver, args.progress), sort_keys=True))
