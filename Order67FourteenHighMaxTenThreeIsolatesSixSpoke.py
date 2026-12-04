"""Replay the six-spoke grade-ten branch at thirteen with a width-nine-or-more maximum."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import json
from math import prod
from typing import NamedTuple

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from Order67FourteenHighMaxTenFourIsolatesIncidence import (
    Choice, Formula, FULL, MAXIMUM, supported_domains,
)
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenThreeIsolates import (
    ISOLATES, ROOT, SIZE, exact_low_labels, low_caps, low_good_mask, terminal_options,
)
from Order67FourteenHighSixXSevenUsedGradeTen import independent, mask
from Order67TerminalScreen import FLOOR, vertices


SPOKES = tuple(range(6))
SPOKE_MASK = mask(SPOKES)
ROOT_SUPPORT = SPOKE_MASK | mask(ISOLATES[:2])
BASES = (
    ((0, 0, 1, 1), ((2, 3), (2, 3))),
    ((0, 0, 1, 2), ((1, 3), (2, 3))),
    ((0, 1, 2, 3), ((0, 1), (2, 3))),
)
EXPECTED = {
    'roots': 55, 'global': 55, 'isolated': 55, 'marked': 55, 'refined': 9,
    'potential-labels': 2432, 'nodes': 387, 'local': 63, 'ordinary': 63,
    'count-pair': 36, 'expanded': 50706, 'paired': 26,
    'represented-exit': 23, 'pure-exit': 3,
}
PURE_DIMENSIONS = {
    11: (361, 345167, 725104),
    20: (357, 291554, 609167),
    25: (388, 310668, 647947),
}


class RootedProjection(HighProjection):
    @cache
    def patterns(self, mark, low):
        options = super().patterns(mark, low)
        if mark == ROOT:
            return tuple(row for row in options
                         if (row.n, row.support, row.z, row.r) == (12, SPOKE_MASK, 2, 4))
        return options


def rooted_cuts():
    """The six selected R give edges of an incidence multigraph at the omissions."""
    for root_edges, extra_edges in BASES:
        base = [0] * SIZE
        for spoke, outside in enumerate(root_edges):
            base[spoke] = (1 << ROOT) | (1 << (outside + 6))
            base[ROOT] |= 1 << spoke
            base[outside + 6] |= 1 << spoke
        for spoke, endpoints in enumerate(extra_edges, start=4):
            for outside in endpoints:
                base[spoke] |= 1 << (outside + 6)
                base[outside + 6] |= 1 << spoke
        available = tuple(edge for edge in combinations(range(4), 2) if edge not in extra_edges)
        for count in range(len(available) + 1):
            for edges in combinations(available, count):
                adj = base.copy()
                for u, v in edges:
                    u += 6
                    v += 6
                    if adj[u] & adj[v]:
                        break
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                else:
                    yield tuple(adj)


def ordinary_domains(shape, lows):
    sums = shape.sums(lows)
    types = tuple((h + c, c) for h, c in zip(shape.degrees, lows)) + ((8, 8),) * len(ISOLATES)
    for mark in (MAXIMUM, *range(SIZE), *ISOLATES):
        grade = shape.order if mark == MAXIMUM else types[mark][0]
        if grade == 6:
            continue
        choices = set()
        for row in terminal_options(shape, lows, sums, None if mark == MAXIMUM else mark):
            if mark == ROOT and row.support != ROOT_SUPPORT:
                continue
            order = grade + row.moves
            selected = tuple(types[v] for v in vertices(row.support))
            bare = 5 * order + sum(b - 5 for b, _ in selected)
            known = bare - FLOOR[order] - row.allowance
            cost = 4 * selected.count((10, 6)) + 5 * selected.count((9, 7))
            allowance = min(row.allowance, 17 * order - 134 - cost - known)
            if allowance >= 0:
                choices.add(Choice(row.support, allowance, row.moves, row.swapped))
        yield mark, tuple(sorted(choices))


def exact_residues(counts, order=13):
    for adj in rooted_cuts():
        counts['roots'] += 1
        degrees = tuple(row.bit_count() for row in adj)
        caps = low_caps(degrees, 4)
        shape = RootedProjection(adj, order, isolate_count=len(ISOLATES), upper_lows=caps)
        if order == 13:
            shape.global_options = tuple(row for row in shape.global_options
                                         if row.support.bit_count() + row.z >= 9)
        top = shape.sums(caps)
        if shape.possible(shape.global_options, top):
            counts['global'] += 1
            if shape.possible(shape.isolated_options, top):
                counts['isolated'] += 1
                if shape.possible(shape.patterns(ROOT, 6), top):
                    counts['marked'] += 1
                    domains = shape.refine(ROOT, forbidden_type=None)
                    if domains and all(7 in domains[v] for v in SPOKES):
                        domains = ((7,),) * len(SPOKES) + domains[len(SPOKES):]
                        counts['refined'] += 1
                        counts['potential-labels'] += prod(map(len, domains))
                        for lows in exact_low_labels(shape, domains, counts):
                            choices = dict(ordinary_domains(shape, lows))
                            if not all(choices.values()):
                                continue
                            counts['ordinary'] += 1
                            good = low_good_mask(degrees, lows)
                            live = supported_domains(choices, good)
                            if live:
                                counts['count-pair'] += 1
                                yield adj, lows, live, good
        RootedProjection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


class Paired(NamedTuple):
    support: int
    allowance: int
    complete: bool
    pairs: tuple[int, ...]


@cache
def pairings(entrants):
    if not entrants:
        return ((),)
    first = entrants & -entrants
    return tuple((first | (1 << v), *tail)
                 for v in vertices(entrants ^ first)
                 for tail in pairings(entrants ^ first ^ (1 << v)))


def low_pairings(adj, pure, lost, entrants):
    if not lost:
        yield from pairings(entrants)
        return
    dropped = (lost & -lost).bit_length() - 1
    possible = entrants & adj[dropped] if pure & (1 << dropped) else entrants
    for u, v in combinations(vertices(possible), 2):
        yield from low_pairings(adj, pure, lost ^ (1 << dropped), entrants ^ mask((u, v)))


def paired_options(adj, pure, mark, options):
    old = adj[mark] if 0 <= mark < SIZE else 0
    paired = set()
    for support, allowance, moves, _ in options:
        lost = old & ~support
        complete = mark != MAXIMUM and support.bit_count() == old.bit_count() + 2 * moves - lost.bit_count()
        if complete:
            for pairs in low_pairings(adj, pure, lost, support & ~old):
                paired.add(Paired(support, allowance, True, tuple(sorted(pairs))))
        else:
            paired.add(Paired(support, allowance, False, ()))
    return tuple(sorted(paired))


def directed(source, row, other, target, good):
    if source == MAXIMUM:
        return True
    excess = 0
    for pair in row.pairs:
        known = (1 << source) | (pair & good)
        shared = known & target.support
        excess += max(0, shared.bit_count() - 2)
        if (other != MAXIMUM and known & (1 << other) and shared.bit_count() == 2
                and target.complete and target.allowance == 0
                and all(group & ~good == 0 for group in target.pairs) and shared not in target.pairs):
            return False
    return excess <= target.allowance


def pair_domains(domains, good):
    while all(domains.values()):
        updated = {
            i: tuple(row for row in options if all(
                any(directed(i, row, j, other, good) and directed(j, other, i, row, good) for other in peers)
                for j, peers in domains.items() if j != i))
            for i, options in domains.items()
        }
        if updated == domains:
            return updated
        domains = updated
    return {}


def pure_mask(adj, lows):
    return mask(ISOLATES) | mask(v for v, (row, c) in enumerate(zip(adj, lows))
                                if (row.bit_count() + c, c) in {(9, 7), (10, 6)})


def paired_residues(counts, order=13):
    for adj, lows, choices, good in exact_residues(counts, order):
        pure = pure_mask(adj, lows)
        domains = {mark: paired_options(adj, pure, mark, rows) for mark, rows in choices.items()}
        counts['expanded'] += sum(map(len, domains.values()))
        live = pair_domains(domains, good)
        if live:
            counts['paired'] += 1
            yield adj, lows, live, good, pure


class RepresentedRows:
    """Necessary constraints on the union of the old-low witnesses and dominators."""

    def __init__(self, adj, lows, domains, good, pure, *, isolate_count=len(ISOLATES)):
        self.adj = adj + (0,) * isolate_count
        self.lows = lows + (8,) * isolate_count
        self.good = good
        self.pure = pure
        self.domains = {mark: rows for mark, rows in domains.items()
                        if mark == MAXIMUM or good & (1 << mark)}
        self.ids = IDPool()
        self.clauses = []
        self.limits = {}
        self.saturation = {}
        self.rows = []
        self.by_high = defaultdict(list)

    def domination_targets(self, mark, row):
        if not row.complete:
            return ()
        omitted = self.pure & ~row.support & ~(1 << mark)
        return tuple(v for v in vertices(omitted) if not self.adj[v] & row.support)

    def saturated_highs(self, mark, support):
        key = (mark, support)
        if key not in self.saturation:
            self.saturation[key] = mask(v for v in vertices(FULL & ~(support | (1 << mark)))
                                        if (self.adj[v] & support).bit_count() >= 2)
        return self.saturation[key]

    def retains_all_unhit(self, row):
        return not row.support & ~self.good

    def copy_bound(self, mark, row, contacts, bound):
        chosen = contacts & row.support
        excess = max(0, chosen.bit_count() - 2)
        if row.complete and contacts & (1 << mark):
            if chosen:
                bound = min(bound, sum(pair & self.good & ~contacts == 0 for pair in row.pairs))
            elif self.retains_all_unhit(row):
                excess += (contacts & self.saturated_highs(mark, row.support)).bit_count()
        return min(bound, row.allowance // excess) if excess else bound

    def add_low_copies(self):
        seeds = set()
        for mark, rows in self.domains.items():
            if mark != MAXIMUM:
                for row in rows:
                    seeds.update((1 << mark) | (pair & self.good) for pair in row.pairs)
                    seeds.update((1 << mark) | (1 << v) for v in self.domination_targets(mark, row))
        allowed = tuple(v for v, c in enumerate(self.lows) if c > 0)
        for size in range(1, 6):
            for chosen in combinations(allowed, size):
                contacts = mask(chosen)
                if not independent(self.adj, contacts) or not any(contacts & seed == seed for seed in seeds):
                    continue
                bound = min(self.lows[v] for v in chosen)
                for mark, options in self.domains.items():
                    bound = max(self.copy_bound(mark, row, contacts, bound) for row in options)
                    if not bound:
                        break
                copies = [self.ids.id() for _ in range(bound)]
                self.clauses.extend([-later, earlier] for earlier, later in zip(copies, copies[1:]))
                for copy in copies:
                    self.rows.append((contacts, copy))
                    for v in chosen:
                        self.by_high[v].append((contacts, copy))
        self.at_most([copy for _, copy in self.rows], 53)
        for v, low in enumerate(self.lows):
            self.at_most([copy for _, copy in self.by_high[v]], low)

    def at_most(self, literals, bound, active=0):
        if bound >= len(literals):
            return
        if bound < 0:
            self.clauses.append([-active] if active else [])
        elif not active:
            self.clauses.extend(CardEnc.atmost(lits=literals, bound=bound, vpool=self.ids,
                                              encoding=EncType.seqcounter).clauses)
        else:
            key = (bound, tuple(sorted(literals)))
            if key not in self.limits:
                gate = self.ids.id()
                self.limits[key] = gate
                encoding = CardEnc.atmost(lits=literals, bound=bound, vpool=self.ids,
                                          encoding=EncType.seqcounter)
                self.clauses.extend([-gate, *clause] for clause in encoding.clauses)
            self.clauses.append([-active, self.limits[key]])

    def add_pair_requirements(self, mark, row, active):
        requirements = tuple(pair & self.good for pair in row.pairs)
        pools = [{copy for contacts, copy in self.by_high[mark] if contacts & need == need}
                 for need in requirements]
        # A chosen subset of slots must have at least that many distinct lows.
        for size in range(1, len(pools) + 1):
            for group in combinations(pools, size):
                candidates = set().union(*group)
                self.at_most([-copy for copy in candidates], len(candidates) - size, active)

    def add_terminals(self):
        for mark, rows in self.domains.items():
            selected = []
            for row in rows:
                active = self.ids.id()
                selected.append(active)
                excess = [copy for contacts, copy in self.rows
                          for _ in range(max(0, (contacts & row.support).bit_count() - 2))]
                if row.complete:
                    retained = [(contacts, copy) for contacts, copy in self.by_high[mark]
                                if not contacts & row.support]
                    hits = [copy for contacts, copy in self.by_high[mark] if contacts & row.support]
                    self.at_most(hits, len(row.pairs), active)
                    self.add_pair_requirements(mark, row, active)
                    for v in self.domination_targets(mark, row):
                        self.clauses.append([-active, *(copy for contacts, copy in retained if contacts & (1 << v))])
                    if self.retains_all_unhit(row):
                        saturated = self.saturated_highs(mark, row.support)
                        excess.extend(copy for contacts, copy in retained
                                      for _ in range((contacts & saturated).bit_count()))
                self.at_most(excess, row.allowance, active)
            self.clauses.append(selected)

    def solve(self, method):
        self.add_low_copies()
        self.add_terminals()
        with Solver(name=method, bootstrap_with=self.clauses) as solver:
            return solver.solve()


def pure_domains(adj, domains):
    result = {}
    for mark, options in domains.items():
        rows = set()
        for support, allowance, complete, pairs in options:
            old = adj[mark] if 0 <= mark < SIZE else 0
            swapped = support & ~old
            if complete and old & ~support == 0 and swapped.bit_count() == 2 * len(pairs):
                rows.add(Choice(support, allowance, len(pairs), swapped))
            else:
                rows.add(Choice(support, allowance, 0, 0))
        result[mark] = tuple(sorted(rows))
    return result


def replay(method):
    counts = Counter()
    cases = tuple(paired_residues(counts))
    for index, (adj, lows, domains, good, pure) in enumerate(cases):
        if index in PURE_DIMENSIONS:
            maximum = (Paired(SPOKE_MASK | mask(ISOLATES), 1, False, ()),)
            if pure != FULL or lows != (7,) * 10 + (6,) or domains[MAXIMUM] != maximum:
                raise ValueError(f'Unexpected pure terminal projection {index}: {adj}, {lows}')
            formula = Formula(adj, lows, good, pure_domains(adj, domains), isolate_count=len(ISOLATES))
            satisfiable = formula.solve(method, pure_highs=True)
            dimensions = len(formula.low_copies), formula.ids.top, len(formula.clauses)
            if dimensions != PURE_DIMENSIONS[index] or satisfiable:
                raise ValueError(f'Unexpected pure incidence result {index}: {dimensions}, SAT={satisfiable}')
            counts['pure-exit'] += 1
        else:
            formula = RepresentedRows(adj, lows, domains, good, pure)
            if formula.solve(method):
                raise ValueError(f'Unexpected represented incidence model {index}: {adj}, {lows}')
            dimensions = len(formula.rows), formula.ids.top, len(formula.clauses)
            counts['represented-exit'] += 1
        print(json.dumps({'case': index, 'dimensions': dimensions, 'satisfiable': False}), flush=True)
    if dict(counts) != EXPECTED:
        raise ValueError(f'Expected {EXPECTED}, found {dict(counts)}')
    return dict(counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', choices=('cadical195', 'glucose42'))
    print(json.dumps(replay(parser.parse_args().solver), sort_keys=True))
