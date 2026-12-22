"""Simultaneous marked support and low-incidence necessary conditions for fourteen X."""

import argparse
from itertools import combinations
import json
from time import monotonic

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


ORDER = 14
MARKS = tuple(range(ORDER))


def mask(vertices):
    return sum(1 << v for v in vertices)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def cycle_partitions(remaining, minimum=4):
    if remaining == 0:
        yield ()
    for size in range(minimum, remaining + 1):
        for tail in cycle_partitions(remaining - size, size):
            yield (size,) + tail


def cycle_graph(sizes):
    graph = []
    for size in sizes:
        start = len(graph)
        graph.extend((1 << (start + (i - 1) % size)) | (1 << (start + (i + 1) % size))
                     for i in range(size))
    return tuple(graph)


def independent_masks(graph, sizes):
    for size in sizes:
        for group in combinations(MARKS, size):
            support = mask(group)
            if all(not graph[v] & support for v in group):
                yield support


class Screen:
    def __init__(self, sizes, orders, counts, ordered, retained, universal, dominance):
        self.graph = cycle_graph(sizes)
        self.odd = any(n % 2 for n in sizes)
        self.orders = orders
        self.counts = counts
        self.ordered = ordered
        self.retained = retained
        self.universal = universal
        self.dominance = dominance
        self.pool = IDPool()
        self.clauses = []
        self.supports = [[] for _ in MARKS]
        self.rows = {}
        self.pairs = {}
        self.profile_clauses()
        self.row_clauses()

    def atmost(self, lits, bound, trigger=None):
        if len(lits) <= bound:
            return
        rows = CardEnc.atmost(lits=lits, bound=bound, vpool=self.pool).clauses
        self.clauses.extend(rows if trigger is None else [[-trigger, *r] for r in rows])

    def equals(self, lits, bound, trigger=None):
        if len(lits) < bound:
            self.clauses.append([] if trigger is None else [-trigger])
            return
        rows = CardEnc.equals(lits=lits, bound=bound, vpool=self.pool).clauses
        self.clauses.extend(rows if trigger is None else [[-trigger, *r] for r in rows])

    def profile_clauses(self):
        for support in independent_masks(self.graph, self.orders):
            moves = support.bit_count() - 4
            for i in MARKS:
                if support & 1 << i or self.graph[i] & ~support:
                    continue
                v = self.pool.id(('support', i, support))
                self.supports[i].append((v, support, moves))
        upper = []
        for i, options in enumerate(self.supports):
            if self.universal:
                self.clauses.append([a for a, _, _ in options])
                thirteens = [a for a, _, moves in options if moves == 3]
                if thirteens:
                    higher = self.pool.id(('some XIII', i))
                    self.clauses.extend([-a, higher] for a in thirteens)
                    upper.append(higher)
            else:
                self.equals([a for a, _, _ in options], 1)
                upper.extend(a for a, _, moves in options if moves == 3)
        self.atmost(upper, 3)
        for i, j in combinations(MARKS, 2):
            for v, s, moves in self.supports[i]:
                for w, t, other_moves in self.supports[j]:
                    common = (s & t).bit_count()
                    if (s & 1 << j and common > other_moves or
                            t & 1 << i and common > moves):
                        self.clauses.append([-v, -w])

    def row_clauses(self):
        by_mark = [[] for _ in MARKS]
        for row in independent_masks(self.graph, range(1, 6)):
            size = row.bit_count()
            if size == 1:
                multiplicity = 8 if self.counts else 1
            else:
                multiplicity = 2 if size == 2 and not self.odd and (self.counts or self.universal) else 1
            copies = tuple(self.pool.id(('low', row, i)) for i in range(multiplicity))
            self.rows[row] = copies
            self.clauses.extend([-later, earlier] for earlier, later in zip(copies, copies[1:]))
            for i in members(row):
                by_mark[i].append((row, copies))
        for marked_rows in by_mark:
            self.atmost([copies[1] for row, copies in marked_rows
                         if row.bit_count() == 2 and len(copies) == 2], 1)
        if self.counts:
            self.atmost([v for copies in self.rows.values() for v in copies], 53)
            for rows in by_mark:
                self.equals([v for _, copies in rows for v in copies], 8)
        if self.universal:
            self.private_rows(by_mark)
        for i in MARKS:
            for v, support, moves in self.supports[i]:
                eligible = []
                saturated = 0
                if self.retained:
                    for j in members(((1 << ORDER) - 1) ^ (support | (1 << i))):
                        room = 2 - (self.graph[j] & support).bit_count()
                        if room == 0:
                            saturated |= 1 << j
                        else:
                            self.atmost([w for row, copies in by_mark[i]
                                         if row & 1 << j and not row & support
                                         for w in copies], room, v)
                for row, vars_low in self.rows.items():
                    common = (row & support).bit_count()
                    if (common >= 3 or (row & 1 << i and moves == 2 and common == 1)
                            or (not common and row & 1 << i and row & saturated)):
                        self.clauses.append([-v, -vars_low[0]])
                    elif row & 1 << i and common:
                        eligible.append((row, vars_low))
                entrants = support & ~self.graph[i]
                if moves == 3:
                    self.equals([w for _, copies in eligible for w in copies], 3, v)
                for j in members(entrants):
                    witnesses = [copies[0] for row, copies in eligible if row & 1 << j]
                    self.clauses.append([-v, *witnesses])
                    if moves == 2:
                        pair = tuple(sorted((i, j)))
                        trigger = self.pool.id(('unique pair', pair))
                        self.clauses.append([-v, trigger])
                        if pair not in self.pairs:
                            self.pairs[pair] = trigger
                            candidates = [w for row, copies in by_mark[i]
                                          if row & 1 << j for w in copies]
                            self.atmost(candidates, 1, trigger)
                if self.ordered and moves == 3:
                    self.ordered_thirteen(i, v, support, entrants, eligible)

    def private_rows(self, by_mark):
        for i, j in combinations(MARKS, 2):
            if self.graph[i] & 1 << j or self.graph[i] & self.graph[j]:
                continue
            candidates = [w for row, copies in by_mark[i] if row & 1 << j
                          for w in copies]
            if self.dominance:
                self.clauses.append([copies[0] for row, copies in by_mark[i] if row & 1 << j])
            pair = (i, j)
            unique = self.pool.id(('unique pair', pair))
            self.pairs[pair] = unique
            multiple = self.pool.id(('multiple pair', pair))
            self.atmost(candidates, 1, -multiple)
            if len(candidates) < 2:
                self.clauses.append([-multiple])
            else:
                clause_rows = CardEnc.atleast(lits=candidates, bound=2, vpool=self.pool).clauses
                self.clauses.extend([-multiple, *row] for row in clause_rows)
            self.clauses.append([-unique, -multiple])
            self.clauses.append([-unique, *candidates])
            self.clauses.extend([-v, multiple, unique] for v in candidates)

        for i in MARKS:
            possible = {}
            for j, k in combinations(MARKS, 2):
                if i in (j, k):
                    continue
                targets = (1 << j) | (1 << k)
                possible[j, k] = [v for v, s, _ in self.supports[i] if s & targets == targets]
            for row, copies in by_mark[i]:
                eligible = [(j, self.pairs[tuple(sorted((i, j)))])
                            for j in members(row ^ (1 << i))
                            if tuple(sorted((i, j))) in self.pairs]
                for triple in combinations(eligible, 3):
                    self.clauses.append([-copies[0], *(-u for _, u in triple)])
                for (j, uj), (k, uk) in combinations(eligible, 2):
                    self.clauses.append([-copies[0], -uj, -uk, *possible[j, k]])

    def ordered_thirteen(self, mark, v, support, entrants, eligible):
        """Check one mixed and two high pairs, allowing the order needed by mixed rows."""
        arrangements = []
        for singleton in members(entrants):
            first, *tail = members(entrants ^ (1 << singleton))
            for second in tail:
                pair = (1 << first) | (1 << second)
                other = entrants ^ pair ^ (1 << singleton)
                if not all(any(row & support == need for row, _ in eligible)
                           for need in (pair, other)):
                    continue
                variant = self.pool.id(('XIII witness', mark, support, singleton, pair))
                arrangements.append(variant)
                for need in (pair, other):
                    self.clauses.append([-variant, *(copies[0] for row, copies in eligible
                                                     if row & support == need)])
                self.clauses.append([-variant, *(copies[0] for row, copies in eligible
                                                 if row & (1 << singleton))])
        self.clauses.append([-v, *arrangements])

    def solve(self, solver_name):
        start = monotonic()
        with Solver(name=solver_name, bootstrap_with=self.clauses) as solver:
            if not solver.solve():
                return {"sat": False, "seconds": round(monotonic() - start, 3),
                        "variables": self.pool.top, "clauses": len(self.clauses)}
            solution = set(solver.get_model())
        supports = [(s, m) for domain in self.supports for v, s, m in domain if v in solution]
        rows = [(s, sum(v in solution for v in variants)) for s, variants in self.rows.items()
                if variants[0] in solution]
        return {"sat": True, "seconds": round(monotonic() - start, 3),
                "variables": self.pool.top, "clauses": len(self.clauses),
                "supports": supports, "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-twelve", action="store_true")
    parser.add_argument("--counts", action="store_true")
    parser.add_argument("--mixed-check", action="store_true")
    parser.add_argument("--retained", action="store_true")
    parser.add_argument("--universal", action="store_true")
    parser.add_argument("--dominance", action="store_true")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("cycles", nargs="*", type=int)
    args = parser.parse_args()
    if args.dominance and not args.universal:
        parser.error("--dominance requires --universal")
    for sizes in [tuple(args.cycles)] if args.cycles else cycle_partitions(ORDER):
        orders = (6,) if args.all_twelve else (6, 7)
        result = Screen(sizes, orders, args.counts, args.mixed_check, args.retained,
                        args.universal, args.dominance).solve(args.solver)
        if args.compact:
            result = {k: v for k, v in result.items() if k not in ('supports', 'rows')}
        print(json.dumps({"cycles": sizes, **result}), flush=True)


if __name__ == "__main__":
    main()
