"""High and old-low incidence refutations for ten or more (9,7) highs."""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighDegreeNineFourSevenSpokes import Projection, write_lrat
from Order67FourteenHighDegreeNineFiveSevenSpokes import ElevenMarkIncidence


HIGHS = tuple(range(14))
RANKS = (6, 7, 8)
GEOMETRY_COUNTS = {10: 77, 11: 110, 12: 162, 13: 33, 14: 7}


def marked_geometries(order):
    """List the unordered path and cycle components of a marked graph."""
    kinds = tuple(sorted([(length, False) for length in range(1, order + 1)] +
                         [(length, True) for length in range(4, order + 1)]))

    def components(remaining, start):
        if not remaining:
            yield ()
            return
        for index in range(start, len(kinds)):
            length, cycle = kinds[index]
            if length > remaining:
                break
            for rest in components(remaining - length, index):
                yield ((length, cycle), *rest)

    for parts in components(order, 0):
        start = 0
        edges = []
        for length, cycle in parts:
            edges.extend((x, x + 1) for x in range(start, start + length - 1))
            if cycle:
                edges.append((start, start + length - 1))
            start += length
        yield tuple(sorted(edges))


class MixedIncidence(Projection):
    def __init__(self, geometry, mark_count, *, include_lows=True):
        self.marks = HIGHS[:mark_count]
        self.others = HIGHS[mark_count:]
        self.clauses = []
        self.cardinality = []
        self.variables = IDPool()
        self.edges = {p: self.variables.id(('edge', *p)) for p in combinations(HIGHS, 2)}
        self.rows = {(i, x): self.variables.id(('chosen', i, x)) for i in self.marks for x in HIGHS}
        self.ranks = {(i, k): self.variables.id(('rank', i, k)) for i in self.marks for k in RANKS}
        self.twelve = {i: self.variables.id(('twelve', i)) for i in self.marks}
        self.two_peers = {i: self.variables.id(('two-peer eleven', i)) for i in self.marks}
        self.c7_outside = {x: self.variables.id(('seven-spoke outside', x)) for x in self.others}
        self.xi_chosen = {}
        self.crossings = {}
        self.chosen_nonmarks = {}
        self.degree_three = {}
        self.clause(*self.twelve.values())
        for i, j, k in combinations(HIGHS, 3):
            self.clause(-self.edge(i, j), -self.edge(i, k), -self.edge(j, k))
        for i, j in combinations(self.marks, 2):
            self.clause(self.edge(i, j) if (i, j) in geometry else -self.edge(i, j))
        for i in self.marks:
            self.build_row(i)
        for x in HIGHS:
            neighbors = [self.edge(x, y) for y in HIGHS if x != y]
            if x in self.marks:
                self.exactly(neighbors, 2)
            else:
                self.at_most(neighbors, 9)
                self.at_most(neighbors, 1, self.c7_outside[x])
                self.build_nonmark_flags(x, neighbors, [self.xi_chosen[i, x] for i in self.marks])
        for i, j in combinations(self.marks, 2):
            common = []
            for x in HIGHS:
                shared = self.both(('shared', i, j, x), self.rows[i, x], self.rows[j, x])
                if x in self.others:
                    shared = self.both(('shared low-good', i, j, x), shared, self.degree_three[x])
                common.append(shared)
            for source, chooser in ((i, j), (j, i)):
                guard = self.rows[chooser, source]
                self.at_most(common, 3, guard)
                xi_guard = self.both(('directed eleven', source, chooser), guard, self.ranks[source, 6])
                self.at_most(common, 2, xi_guard)
        for x, y in zip(self.others, self.others[1:]):
            left = [self.rows[i, x] for i in self.marks] + [self.edge(i, x) for i in self.marks]
            right = [self.rows[i, y] for i in self.marks] + [self.edge(i, y) for i in self.marks]
            self.order_pair(('high prefix', x), left, right)
        if include_lows:
            self.build_lows()

    def build_row(self, i):
        xi, narrow, wide = (self.ranks[i, k] for k in RANKS)
        self.exactly([xi, narrow, wide], 1)
        self.clause(-self.twelve[i], -xi)
        self.clause(self.twelve[i], xi)
        self.clause(-self.rows[i, i])
        choices = [self.rows[i, x] for x in HIGHS]
        peers = [self.rows[i, x] for x in self.marks if x != i]
        for size in RANKS:
            self.exactly(choices, size, self.ranks[i, size])
        self.clause(-self.two_peers[i], xi)
        self.exactly(peers, 2, self.two_peers[i])
        more = self.both(('wider eleven', i), xi, -self.two_peers[i])
        self.at_most([-v for v in peers], len(peers) - 3, more)
        self.at_most([-v for v in peers], len(peers) - 4, wide)
        for x in self.others:
            row = self.rows[i, x]
            spoke = self.c7_outside[x]
            self.xi_chosen[i, x] = self.both(('chosen in eleven', i, x), xi, row)
            self.clause(-xi, -row, -spoke)
            self.clause(-self.twelve[i], -row, spoke)
            self.clause(-self.twelve[i], row, -spoke)
            self.clause(-narrow, -row)
        for x in HIGHS:
            if x != i:
                self.clause(-self.edge(i, x), self.rows[i, x])
        for x, y in combinations(HIGHS, 2):
            self.clause(-self.rows[i, x], -self.rows[i, y], -self.edge(x, y))
        for x in HIGHS:
            hits = [
                self.both(('crossing', i, x, y), self.rows[i, y], self.edge(x, y))
                for y in HIGHS if y != x
            ]
            self.crossings[i, x] = hits
            self.at_most(hits, 2, xi)
            omitted = self.both(('omitted at twelve', i, x), self.twelve[i], -self.rows[i, x])
            self.at_most([-v for v in hits], len(hits) - 2, omitted)

    def build_lows(self):
        # The exclusive retained spokes omitted here are distinct globally.
        slots = tuple(range(min(6 * len(self.marks), 53 - len(self.marks))))
        masks = {j: [self.variables.id(('low contact', j, x)) for x in HIGHS] for j in slots}
        for mask in masks.values():
            for x in self.others:
                self.clause(-mask[x], *(mask[i] for i in self.marks))
            self.at_most(mask, 5)
            for (x, y), edge in self.edges.items():
                self.clause(-edge, -mask[x], -mask[y])
        for j in slots[:-1]:
            self.order_pair(('low prefix', j), masks[j], masks[j + 1])
        for x in HIGHS:
            represented = [mask[x] for mask in masks.values()]
            if x in self.marks:
                self.exactly(represented, 6)
            else:
                neighbors = [self.edge(x, y) for y in HIGHS if y != x]
                self.at_most(represented, 7)
                self.at_most(neighbors + represented, 9)
        for i in self.marks:
            discarded = []
            retained = []
            for j, mask in masks.items():
                hits = [
                    self.both(('selected low contact', i, j, x), mask[x], self.rows[i, x])
                    for x in HIGHS
                ]
                self.at_most(hits, 2)
                moved = self.variables.id(('discarded', i, j))
                self.clause(-moved, mask[i])
                self.clause(-moved, -self.ranks[i, 7], *hits)
                full = self.both(('two-peer discard', i, j), moved, self.two_peers[i])
                self.exactly(hits, 2, full)
                for hit in hits:
                    self.clause(-mask[i], moved, -hit)
                discarded.append(moved)
                retained.append(self.both(('retained', i, j), mask[i], -moved))
            self.exactly(discarded, 2, self.ranks[i, 6])
            self.exactly(discarded, 3, self.twelve[i])
            possibly_impure_common = [
                self.both(('outside seven-spoke mate', i, y), self.edge(i, y), self.c7_outside[y])
                for y in self.others
            ]
            for x in HIGHS:
                if x == i:
                    continue
                extra = [
                    self.both(('retained contact', i, j, x), kept, masks[j][x])
                    for j, kept in enumerate(retained)
                ]
                self.at_most(self.crossings[i, x] + extra, 2, self.ranks[i, 6])
                self.at_most(extra, 0, self.twelve[i])
                witnesses = [
                    self.both(('discarded contact', i, j, x), removed, masks[j][x])
                    for j, removed in enumerate(discarded)
                ]
                guards = [-self.rows[i, x], self.edge(i, x)]
                if x in self.others:
                    guards.append(-self.degree_three[x])
                self.clause(*guards, *witnesses)
                common_high = [
                    self.both(('common high', i, x, y), self.edge(i, y), self.edge(x, y))
                    for y in HIGHS if y not in (i, x)
                ]
                common_low = [
                    self.both(('common low', i, x, j), mask[i], mask[x])
                    for j, mask in masks.items()
                ]
                condition = [self.edge(i, x), *common_high, *common_low]
                if x in self.others:
                    # A T may have nonbare high neighbors only among the
                    # outside seven-spoke vertices. Allow one at an old mate.
                    condition.extend([-self.chosen_nonmarks[x], -self.degree_three[x]])
                    condition.extend(possibly_impure_common)
                self.clause(*condition)


def possible_geometry(mark_count, geometry):
    if mark_count <= 12:
        return True
    degree = [0] * mark_count
    for x, y in geometry:
        degree[x] += 1
        degree[y] += 1
    if mark_count == 14:
        return all(value == 2 for value in degree)
    # The lone exterior high cannot fill a degree-two deficit at an
    # isolate or meet both ends of a one-edge component.
    return min(degree) >= 1 and all(degree[x] + degree[y] > 2 for x, y in geometry)


def incidence(mark_count, geometry, mixed, *, include_lows=True):
    if not mixed:
        return ElevenMarkIncidence(
            geometry, mark_count=mark_count, reserve=1, low_limit=53 - mark_count, include_lows=include_lows
        )
    instance = MixedIncidence(geometry, mark_count, include_lows=include_lows)
    if mark_count == 10:
        # Four outside seven-spoke highs contradict the low count.
        instance.at_most(list(instance.c7_outside.values()), 3)
    return instance


def incidence_profiles(mark_count):
    geometries = tuple(
        geometry for geometry in marked_geometries(mark_count) if possible_geometry(mark_count, geometry)
    )
    if len(geometries) != GEOMETRY_COUNTS[mark_count]:
        raise ValueError(f'Unexpected marked geometry count: {len(geometries)}')
    for index, geometry in enumerate(geometries):
        for name, mixed in (('eleven', False), ('mixed', True)):
            if mark_count >= 12:
                # Reuse the weaker formula whenever the high data suffice.
                high_only = incidence(mark_count, geometry, mixed, include_lows=False)
                with Solver(name='gluecard4') as solver:
                    high_only.append_native(solver)
                    high_unsat = not solver.solve()
                if high_unsat:
                    yield f'{name}-{index:02}', high_only
                    continue
            yield f'{name}-{index:02}', incidence(mark_count, geometry, mixed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--marks', type=int, choices=GEOMETRY_COUNTS, default=10)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solver', choices=('gluecard4', 'minicard', 'cadical195'), default='gluecard4')
    mode.add_argument('--lrat-dir', type=Path, help='Write DIMACS formulas and LRAT certificates.')
    parser.add_argument('--cadical', default='cadical', help='CaDiCaL executable for certificate generation.')
    args = parser.parse_args()
    if args.lrat_dir is not None:
        args.lrat_dir.mkdir(parents=True, exist_ok=True)
    for stem, instance in incidence_profiles(args.marks):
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
                raise ValueError(f'Surviving incidence for {args.marks} marks at {stem}')
        print(f'{stem}: {args.solver} UNSAT', flush=True)


if __name__ == '__main__':
    main()
