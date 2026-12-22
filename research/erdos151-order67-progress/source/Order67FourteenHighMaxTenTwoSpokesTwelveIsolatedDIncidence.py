"""Check low incidence for the remaining two-isolate (10,6) projections."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from Order67FourteenHighMaxTenTenEightSpokes import terminal_choices
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import XII_LABEL_SHA256, receipt_records
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedDDiscard import replay as discard_replay
from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import Paired, low_pairings, pair_domains
from Order67FourteenHighMaxTenThreeIsolatesTwelveIncidence import FullIncidence
from Order67TerminalScreen import FLOOR, vertices
from pysat.solvers import Solver


MARKS = (12, 13)
MARK_MASK = (1 << MARKS[0]) | (1 << MARKS[1])
ROOT = 6
ROOT_SUPPORT = ((1 << ROOT) - 1) | MARK_MASK
D_R = {(10, 6), (9, 7)}


def domains_for(graph, label, *, d_branch=True):
    adj = (*graph, 0, 0)
    lows = (*label, 8, 8)
    types = tuple((row.bit_count() + c, c) for row, c in zip(adj, lows, strict=True))
    pure = MARK_MASK | sum(1 << v for v, type_ in enumerate(types) if type_ in D_R)
    choices = terminal_choices((graph, (0,) * len(graph), 0, 2, label),
                               independence=12, low_good_types=tuple(D_R))
    good = choices.low_good | pure
    costs = tuple(14 - grade if pure & (1 << v) else 0
                  for v, (grade, _) in enumerate(types))
    domains = {mark: set() for mark in choices.marks}
    for mark, row in choices.options:
        support, order, raw_allowance, _, _ = row
        if d_branch and mark == ROOT and (order != 12 or support != ROOT_SUPPORT):
            continue
        width = support.bit_count()
        if d_branch and mark >= 0 and types[mark] == (10, 6) and (order != 12 or width != 8):
            continue
        raw_degree = 5 * (order - width) + sum(types[v][0] for v in vertices(support))
        fixed_excess = raw_degree - FLOOR[order] - raw_allowance
        ordinary_cost = sum(costs[v] for v in vertices(support))
        allowance = min(raw_allowance, 17 * order - 134 - fixed_excess - ordinary_cost)
        if allowance < 0:
            continue
        old = adj[mark] if mark >= 0 else 0
        lost = old & ~support
        moves = order - types[mark][0] if mark >= 0 else 0
        complete = mark >= 0 and width == old.bit_count() + 2 * moves - lost.bit_count()
        if complete:
            for pairs in low_pairings(adj, pure, lost, support & ~old):
                domains[mark].add(Paired(support, allowance, True, tuple(sorted(pairs))))
        else:
            domains[mark].add(Paired(support, allowance, False, ()))
    return adj, lows, domains, good, pure


class TwoIsolateIncidence(FullIncidence):
    def __init__(self, adj, lows, domains, good, pure):
        super().__init__(adj[:12], lows[:12], domains, good, pure, pure, None, isolate_count=2)
        self.shared = []

    def retains_all_unhit(self, row):
        # Each complete row swaps distinct pairs into distinct old slots.
        # A low-good entrant guarantees a bare hit at its discarded low.
        return all(pair & self.good for pair in row.pairs)

    def compulsory_pairs(self):
        left, right = MARKS
        required = {(left, right)}
        required.update((v, mark) for mark in MARKS for v in vertices(self.good & ~MARK_MASK))
        for a, b in combinations(vertices(self.good & ~MARK_MASK), 2):
            if self.adj[a] & (1 << b) or self.adj[a] & self.adj[b]:
                continue
            if any(self.pure & (1 << source)
                   and (self.pure & (1 << other) or not self.adj[source] & ~self.pure)
                   for source, other in ((a, b), (b, a))):
                required.add((a, b))
        return tuple(sorted(required))

    def add_common_lows(self):
        left, right = MARKS
        self.shared = [copy for contacts, copy in self.by_high[left] if contacts & (1 << right)]
        for mark, v in self.compulsory_pairs():
            pool = [copy for contacts, copy in self.by_high[mark]
                    if contacts & (1 << v) and copy == self.copies[contacts][0]]
            if not pool:
                return mark, v
            self.clauses.append(pool)
        return None

    def original_row_requirement(self, mark, row, active):
        super().original_row_requirement(mark, row, active)
        if row.support & MARK_MASK == MARK_MASK:
            chosen_pure_nonmarks = (row.support & self.pure & ~MARK_MASK).bit_count()
            self.at_most(self.shared, 8 + row.allowance - chosen_pure_nonmarks, active)


def probe(graph, label, solver_names, *, d_branch=True):
    adj, lows, domains, good, pure = domains_for(graph, label, d_branch=d_branch)
    paired = pair_domains({v: tuple(sorted(rows)) for v, rows in domains.items()}, good)
    if not paired:
        return dict(result='paired-exit')
    formula = TwoIsolateIncidence(adj, lows, paired, good, pure)
    reason = formula.add_low_copies()
    if reason is not None:
        return dict(result='empty-pool', reason=reason)
    formula.add_terminals()
    dimensions = (len(formula.copies), formula.ids.top, len(formula.clauses))
    for solver_name in solver_names:
        with Solver(name=solver_name, bootstrap_with=formula.clauses) as solver:
            if solver.solve():
                return dict(result='sat', solver=solver_name, dimensions=dimensions)
    return dict(result='unsat', solvers=solver_names, dimensions=dimensions)


def read_labels(path):
    labels = []
    digest = sha256()
    for record in receipt_records(path):
        if 'graph' in record:
            case = (tuple(record['graph']), tuple(record['label']))
            labels.append(case)
            digest.update((json.dumps(case, separators=(',', ':')) + '\n').encode())
    if digest.hexdigest() != XII_LABEL_SHA256:
        raise ValueError(f'Unexpected XII label stream fingerprint: {digest.hexdigest()}')
    return labels


def replay(labels, solver_names):
    checked, survivors = discard_replay(labels)
    print(json.dumps(dict(checked=checked, discarded=checked - len(survivors),
                          survivors=len(survivors))), flush=True)
    scores = Counter()
    for graph, label in sorted(survivors):
        result = probe(graph, label, solver_names)
        scores[result['result']] += 1
        print(json.dumps(dict(graph=graph, label=label, **result)), flush=True)
    if scores['sat']:
        raise ValueError(f'Incidence projections still admit models: {scores}')
    print(json.dumps(dict(scores)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipts', type=Path)
    parser.add_argument('--solver', action='append', choices=('cadical195', 'glucose42'),
                        help='Run a chosen solver; by default replay with both')
    args = parser.parse_args()
    replay(read_labels(args.receipts), args.solver or ['cadical195', 'glucose42'])


if __name__ == '__main__':
    main()
