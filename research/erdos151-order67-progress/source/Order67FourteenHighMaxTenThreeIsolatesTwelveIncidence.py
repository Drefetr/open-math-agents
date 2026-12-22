"""Replay the all-isolate three-mark branch at ordinary independence twelve."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations

import Order67FourteenHighMaxTenThreeIsolatesSixSpoke as base
from Order67FourteenHighMaxTenElevenEightSpokes import possible_append
from Order67TerminalScreen import independent_masks


EXPECTED = {
    'roots': 55, 'global': 55, 'isolated': 55, 'marked': 55, 'refined': 9,
    'potential-labels': 2432, 'nodes': 387, 'local': 63, 'ordinary': 63,
    'count-pair': 45, 'expanded': 82582, 'paired': 39,
    'represented-exit': 16, 'empty-pool': 14, 'unsat': 9,
}


class FullIncidence(base.RepresentedRows):
    def __init__(self, adj, lows, domains, good, pure, high_good, append_shape,
                 *, isolate_count=len(base.ISOLATES)):
        super().__init__(adj, lows, domains, good, pure, isolate_count=isolate_count)
        self.high_good = high_good
        self.append_shape = append_shape
        self.copies = {}

    def add_low_copies(self):
        for contacts in independent_masks(self.adj, base.FULL):
            if not 1 <= contacts.bit_count() <= 5:
                continue
            chosen = tuple(base.vertices(contacts))
            bound = min(self.lows[v] for v in chosen)
            for mark, rows in self.domains.items():
                bound = max(self.copy_bound(mark, row, contacts, bound) for row in rows)
                if not bound:
                    break
            if not bound:
                continue
            copies = tuple(self.ids.id() for _ in range(bound))
            self.copies[contacts] = copies
            self.clauses.extend([-later, earlier] for earlier, later in zip(copies, copies[1:]))
            self.rows.extend((contacts, copy) for copy in copies)
            for v in chosen:
                self.by_high[v].extend((contacts, copy) for copy in copies)
        self.at_most([copy for _, copy in self.rows], 53)
        for v, low in enumerate(self.lows):
            literals = [copy for _, copy in self.by_high[v]]
            if len(literals) < low:
                return f'high {v} has only {len(literals)} of {low} required low spokes'
            self.at_most(literals, low)
            self.at_most([-copy for copy in literals], len(literals) - low)
        missing = self.add_common_lows()
        if missing is not None:
            return f'highs {missing[0]} and {missing[1]} have no possible required common low'
        self.add_augment_bounds()

    def add_common_lows(self):
        """Force a common low when the otherwise independent append fails."""
        for a, b in combinations(range(len(self.adj)), 2):
            if self.adj[a] & (1 << b) or self.adj[a] & self.adj[b]:
                continue
            if any(
                self.high_good & (1 << x) and self.good & (1 << y)
                and (self.high_good & (1 << y) or not self.adj[x] & ~self.high_good)
                and not possible_fixed_high_append(self.append_shape, x, y)
                for x, y in ((a, b), (b, a))
            ):
                copies = [copy for contacts, copy in self.by_high[a]
                          if contacts & (1 << b) and self.copies[contacts][0] == copy]
                if not copies:
                    return a, b
                self.clauses.append(copies)

    def add_augment_bounds(self):
        """Bound low families that can extend an ordinary independent high set."""
        bounds = {}
        for support in independent_masks(self.adj, self.good):
            size = support.bit_count()
            if size <= 4 or (support & ~self.high_good).bit_count() > 1:
                continue
            for mark, low in enumerate(self.lows):
                if low <= 12 - size or support & (1 << mark):
                    continue
                misses = tuple(copy for contacts, copy in self.by_high[mark] if not contacts & support)
                bounds[misses] = min(12 - size, bounds.get(misses, 12))
            if size >= 7:
                disjoint = tuple((mask, copies) for mask, copies in self.copies.items()
                                 if not mask & support)
                for group in combinations(base.vertices(base.FULL ^ support), 3):
                    trio = base.mask(group)
                    copies = tuple(copy for mask, values in disjoint if (mask & trio).bit_count() >= 2
                                   for copy in values)
                    bounds[copies] = min(12 - size, bounds.get(copies, 12))
        for copies, bound in bounds.items():
            self.at_most(list(copies), bound)

    def add_private_constraints(self, mark, row, active):
        """Use necessary low domination and private capacity at pure anchors."""
        retained = {mask: copies[0] for mask, copies in self.copies.items()
                    if mask & (1 << mark) and not mask & row.support}
        slots = defaultdict(list)
        outside = base.FULL & ~(row.support | (1 << mark))
        for v in base.vertices(outside & self.pure):
            cross = self.adj[v] & row.support
            if cross.bit_count() == 1 and cross & self.pure:
                slots[cross].append((0, [copy for mask, copy in retained.items() if mask & (1 << v)]))
        for mask, copies in self.copies.items():
            cross = mask & row.support
            if mask in retained or cross.bit_count() >= 2:
                continue
            meets = [copy for other, copy in retained.items() if not mask & other]
            if not cross:
                self.clauses.append([-active, -copies[0], *meets])
            elif cross & self.pure:
                slots[cross].extend((-copy, meets) for copy in copies)
        for candidates in slots.values():
            if len(candidates) <= 1:
                continue
            forced = []
            for absent, meets in candidates:
                private = self.ids.id()
                forced.append(private)
                antecedent = [absent] if absent else []
                self.clauses.append([-active, *antecedent, *meets, private])
            self.at_most(forced, 1, active)

    def add_terminals(self):
        for mark, options in self.domains.items():
            selected = []
            for row in options:
                active = self.ids.id()
                selected.append(active)
                if mark == base.MAXIMUM:
                    chosen_lows = 12 - row.support.bit_count()
                    hits = [copy for contacts, copy in self.rows if contacts & row.support]
                    self.at_most(hits, 53 - chosen_lows, active)
                elif row.complete and not row.support & ~self.good:
                    self.add_private_constraints(mark, row, active)
                self.original_row_requirement(mark, row, active)
            self.clauses.append(selected)

    def original_row_requirement(self, mark, row, active):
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


def possible_fixed_high_append(shape, source, entrant):
    """Use the distinct old high entrant in the loss and growth bounds."""
    grade = shape.degrees[source] + shape.caps[source]
    for order in range(max(9, grade + 1), shape.order + 1):
        moves = order - grade - 1
        for support, width, base_grade, excess, shortage, crosses, spokes in shape.contexts:
            if support & (1 << source):
                continue
            old_highs = crosses[source]
            losses = shape.degrees[source] - old_highs + int(not support & (1 << entrant))
            if losses > moves or width > shape.degrees[source] + 1 + 2 * moves - losses:
                continue
            retained_lows = max(0, shape.caps[source] - moves + losses)
            if retained_lows + width > order:
                continue
            required = base.FLOOR[order]
            deficit = 8 * width - spokes
            off_shortage = shortage - max(0, 2 - old_highs)
            if deficit + off_shortage > 5 * order + 28 + width - retained_lows - required:
                continue
            off_excess = excess - max(0, old_highs - 2)
            center_excess = max(0, old_highs + retained_lows - 2)
            if 5 * order + base_grade + spokes >= required + off_excess + center_excess:
                return True
    return False


def solve_full(adj, lows, solver_name):
    caps = base.low_caps(tuple(row.bit_count() for row in adj), 4)
    shape = base.RootedProjection(adj, 12, isolate_count=3, upper_lows=caps)
    full_adj, full_lows = adj + (0,) * 3, lows + (8,) * 3
    append_shape = base.HighProjection(full_adj, 12, isolate_count=0, upper_lows=full_lows)
    pure = base.pure_mask(adj, lows)
    good = base.low_good_mask(shape.degrees, lows)
    high_good = pure
    for i, (row, c) in enumerate(zip(full_adj, full_lows, strict=True)):
        if row.bit_count() + c >= 8:
            if not possible_append(append_shape, i, full_lows):
                good |= 1 << i
            if not possible_append(append_shape, i, full_lows, high=True):
                high_good |= 1 << i
    choices = base.supported_domains(dict(base.ordinary_domains(shape, lows)), good)
    paired = {i: base.paired_options(adj, pure, i, rows) for i, rows in choices.items()}
    live = base.pair_domains(paired, good)
    base.RootedProjection.patterns.cache_clear()
    base.HighProjection.patterns.cache_clear()
    if not live:
        return {'result': 'paired-exit', 'expanded': sum(map(len, paired.values()))}
    check = FullIncidence(adj, lows, live, good, pure, high_good, append_shape)
    contradiction = check.add_low_copies()
    if contradiction is not None:
        return {'result': 'empty-pool', 'reason': contradiction}
    check.add_terminals()
    dimensions = (len(check.copies), check.ids.top, len(check.clauses))
    if any(not clause for clause in check.clauses):
        return {'result': 'empty-clause', 'dimensions': dimensions}
    with base.Solver(name=solver_name, bootstrap_with=check.clauses) as solver:
        satisfiable = solver.solve()
    return {'result': 'sat' if satisfiable else 'unsat', 'dimensions': dimensions}


def replay(solver_name):
    counts = Counter()
    cases = tuple(base.paired_residues(counts, order=12))
    for index, (adj, lows, domains, good, pure) in enumerate(cases):
        represented = base.RepresentedRows(adj, lows, domains, good, pure)
        if represented.solve(solver_name):
            result = solve_full(adj, lows, solver_name)
        else:
            dimensions = len(represented.rows), represented.ids.top, len(represented.clauses)
            result = {'result': 'represented-exit', 'dimensions': dimensions}
        if result['result'] == 'sat':
            raise ValueError(f'Unexpected surviving incidence case {index}: {adj}, {lows}')
        counts[result['result']] += 1
        print(json.dumps({'case': index, **result}), flush=True)
    if any(counts[stage] != expected for stage, expected in EXPECTED.items()):
        raise ValueError(f'Expected {EXPECTED}, found {dict(counts)}')
    print(json.dumps(counts, sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', default='cadical195', choices=('cadical195', 'glucose42'))
    replay(parser.parse_args().solver)
