"""Replay 5X+A and 5X+D with seven X and no Y or lower eights."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json

from Order67FourteenHighSevenXNoLowerWide import ROOT, cuts, completions
from Order67FourteenHighSevenXSoleVBroad import Support, compatible, compatible_supports, mask_of
from Order67TerminalScreen import ALL, Projection, vertices

X = tuple(range(7))
G = tuple(range(7, 14))
X_MASK = (1 << 7) - 1
KINDS = dict(A=(10, 7), R=(9, 7), D=(10, 6), C=(11, 6), Q=(10, 5), S=(9, 6))
HIGH_DEGREES = {kind: grade - low for kind, (grade, low) in KINDS.items()}
ALLOWED_DEGREES = frozenset(HIGH_DEGREES.values())
FIXED_LOWS = {2: 7, 4: 6}
ROOTS = {'A': (7, 705), 'D': (6, 455)}
EXPECTED = {
    'A': dict(cuts=705, graphs=2091005, terminal=2090333, full_local=672, compatible=1811,
              discarded=1512, witness_candidates=299, projection_labels=7080),
    'D': dict(cuts=455, graphs=507981, terminal=507789, full_local=192, compatible=306,
              discarded=276, witness_candidates=30, projection_terminal=338, projection_incidence=412),
}


def profile_table():
    table = defaultdict(list)
    for count in range(1, 5):
        width = 6 - count
        for types in combinations_with_replacement(KINDS, count):
            if width == 5 and types not in (('A',), ('D',)):
                continue
            deficit = sum(8 - KINDS[k][1] for k in types)
            surplus = sum(KINDS[k][0] - 10 for k in types)
            degrees = tuple(sorted(HIGH_DEGREES[k] for k in types))
            for shortage in range(5 - deficit):
                excess = surplus + deficit + shortage - 4
                if 0 <= excess <= surplus:
                    table[width, degrees].append((shortage, excess, 4-deficit-shortage,
                                                   types.count('A'), types.count('C')))
    return table


TABLE = profile_table()


def terminal_options(adjacency, degrees, mark, maximum_x, *, co_root_x=ROOT & X_MASK, x_mask=X_MASK, table=TABLE):
    old = adjacency[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adjacency[v]
    available = ALL ^ blocked
    available_x = tuple(vertices(available & x_mask))
    available_g = tuple(vertices(available & ~x_mask))
    old_x = (old & x_mask).bit_count()
    for width in range(max(2, old_x), min(maximum_x, old_x + 4) + 1):
        for new_x in combinations(available_x, width - old_x):
            new_x_mask = mask_of(new_x)
            if any(adjacency[v] & new_x_mask for v in new_x):
                continue
            if co_root_x & (1 << mark) and ((old | new_x_mask) & co_root_x).bit_count() > 2:
                continue
            blocked_g = 0
            for v in new_x:
                blocked_g |= adjacency[v]
            candidates_g = tuple(v for v in available_g if not blocked_g & (1 << v))
            for new_g in combinations(candidates_g, 4 - len(new_x)):
                new_g_mask = mask_of(new_g)
                if any(adjacency[v] & new_g_mask for v in new_g):
                    continue
                support = old | new_x_mask | new_g_mask
                generic = tuple(vertices(support & ~x_mask))
                rows = table.get((width, tuple(sorted(degrees[v] for v in generic))), ())
                if not rows:
                    continue
                crossing = tuple((adjacency[v] & support).bit_count()
                                 for v in vertices(ALL ^ support ^ (1 << mark)))
                shortage = sum(max(0, 2-d) for d in crossing)
                excess = sum(max(0, d-2) for d in crossing)
                h3 = tuple(v for v in generic if degrees[v] == 3)
                h5 = tuple(v for v in generic if degrees[v] == 5)
                aliases = mask_of((*h3, *h5))
                for row_s, row_e, slack, a_count, c_count in rows:
                    if (row_s, row_e) != (shortage, excess):
                        continue
                    for a_set, c_set in product(combinations(h3, a_count), combinations(h5, c_count)):
                        high = mask_of((*a_set, *c_set))
                        yield Support(support, (support & x_mask) | high,
                                            high, aliases ^ high, slack)


def c_domains(degrees, supports, *, fixed_lows=FIXED_LOWS):
    marks = len(supports)
    x_mask = (1 << marks) - 1
    used = high = low = 0
    for s in supports:
        used |= s.mask & ~x_mask
        high |= s.c
        low |= s.q
    result = [(8,)] * marks
    for v in range(marks, len(degrees)):
        h = degrees[v]
        bit = 1 << v
        if high & bit:
            result.append((7 if h == 3 else 6,))
        elif low & bit:
            result.append((6 if h == 3 else 5,))
        elif used & bit:
            result.append((fixed_lows[h],))
        else:
            result.append(tuple(c for c in range(8) if 6 <= h+c <= 11 and (h+c < 11 or c == 6)))
    return result


class PureXProjection(Projection):
    """Generic moves respect X purity and the seven fixed X terminals."""

    def __init__(self, adjacency, lows, supports, single_witness):
        super().__init__(adjacency, lows, tuple(s.mask for s in supports))
        self.supports = supports
        self.low_pure = self.x_mask | mask_of(v for v in vertices(ALL ^ self.x_mask) if (self.h[v]+lows[v], lows[v]) in
                                        (KINDS['A'], KINDS['C']))
        self.single_witness = single_witness
        if not single_witness:
            return
        x_pairs = tuple(tuple({mask_of(pair) & self.low_pure for pair in
                               combinations(vertices(s.mask & ~adjacency[i]), 2)})
                        for i, s in enumerate(supports))
        saturated = tuple(mask_of(v for v in vertices(ALL ^ s.mask ^ (1 << i))
                                  if (adjacency[v] & s.mask).bit_count() >= 2)
                          for i, s in enumerate(supports))

        @lru_cache(maxsize=None)
        def witness_can_fit(highs, discarded):
            if highs.bit_count() > 5 or any(adjacency[v] & highs for v in vertices(highs)):
                return False
            if any((s.mask & highs).bit_count() > 2 + s.slack for s in supports):
                return False
            for i in vertices(highs & self.x_mask & ~discarded):
                s = supports[i]
                if s.mask & highs or (saturated[i] & highs).bit_count() > s.slack:
                    return any(witness_can_fit(highs | pair, discarded | (1 << i)) for pair in x_pairs[i])
            return True

        self.witness_can_fit = witness_can_fit

    def _terminal_options(self, mark, b, c, grades, deficits):
        old = self.adj[mark]
        for row in super()._terminal_options(mark, b, c, grades, deficits):
            n, support, _, _ = row
            lost = old & ~support
            entrants = support & ~old
            moves = n - b[mark]
            old_low_losses = max(0, c[mark] - (n - support.bit_count()))
            if any(s.mask & (1 << mark) and (s.mask & support & self.low_pure).bit_count() >
                   2 * moves - old_low_losses + s.slack for s in self.supports):
                continue
            if self.single_witness and mark >= len(self.supports) and moves and old_low_losses == moves:
                @lru_cache(maxsize=None)
                def pairable(unmatched):
                    if not unmatched:
                        return True
                    first = unmatched & -unmatched
                    for v in vertices(unmatched ^ first):
                        pair = first | (1 << v)
                        if (self.witness_can_fit((1 << mark) | (pair & self.low_pure), 0)
                                and pairable(unmatched ^ pair)):
                            return True
                    return False

                if not pairable(entrants):
                    continue
            restricted = entrants.bit_count() - 2 * (moves - lost.bit_count())
            if restricted <= 0:
                yield row
                continue
            positions = []
            for v in vertices(lost):
                allowed = entrants & self.adj[v]
                if v >= len(self.supports):
                    allowed |= entrants & ~self.x_mask
                positions.extend((allowed, allowed))
            partners = [0] * len(positions)

            def place(bit, tried):
                for at, allowed in enumerate(positions):
                    if at not in tried and allowed & bit:
                        tried.add(at)
                        if not partners[at] or place(partners[at], tried):
                            partners[at] = bit
                            return True
                return False

            matched = 0
            for v in vertices(entrants):
                matched += place(1 << v, set())
                if matched >= restricted:
                    yield row
                    break


def discarded_pairing(adjacency, supports, lows):
    """Ordered low witnesses. Selected supports have zero or one further excess unit."""
    marks = range(len(supports))
    x_mask = (1 << len(supports)) - 1
    chosen = tuple(s.mask for s in supports)
    slack = tuple(s.slack for s in supports)
    pure = 0
    for option in supports:
        pure |= option.good
    crossings = tuple(tuple((1 << v, (adjacency[v] & support).bit_count())
                            for v in vertices(ALL ^ support ^ (1 << mark)))
                      for mark, support in enumerate(chosen))
    saturated = tuple(mask_of(bit.bit_length() - 1 for bit, degree in column if degree >= 2)
                      for column in crossings)

    @lru_cache(maxsize=None)
    def permitted(low):
        return (low.bit_count() <= 5 and
                all((low & support).bit_count() <= 2 + limit for support, limit in zip(chosen, slack))
                and not any(adjacency[v] & low for v in vertices(low)))

    @lru_cache(maxsize=None)
    def requires(marks, low):
        return mask_of(v for v in vertices(low & x_mask & ~marks)
                       if chosen[v] & low or (saturated[v] & low).bit_count() > slack[v])

    def merge(first, second):
        m, l, f = first
        n, r, g = second
        low = l | r
        forbidden = f | g
        if m & n or low & forbidden or not permitted(low):
            return None
        return m | n, low, forbidden

    variants = []
    for mark, support in enumerate(chosen):
        alternatives = []
        entrants = support & ~adjacency[mark]
        for first in combinations(vertices(entrants), 2):
            first_pair = mask_of(first)
            second_pair = entrants ^ first_pair
            a = (1 << mark, (1 << mark) | (first_pair & pure), 0)
            b = (1 << mark, (1 << mark) | (second_pair & pure), first_pair)
            if permitted(a[1]) and permitted(b[1]):
                alternatives.append((a, b))
        if not alternatives:
            return False
        variants.append(tuple(alternatives))

    @lru_cache(maxsize=None)
    def compatible(i, pair, j, other):
        need_pair = mask_of(k for k, (marks, low, _) in enumerate(pair)
                            if requires(marks, low) & (1 << j))
        need_other = mask_of(k for k, (marks, low, _) in enumerate(other)
                             if requires(marks, low) & (1 << i))
        if not (need_pair or need_other):
            return True
        allows = tuple(tuple(merge(a, b) is not None for b in other) for a in pair)
        if allows[0][0] and allows[1][1] or allows[0][1] and allows[1][0]:
            return True
        return any(allows[x][y] and need_pair & ~(1 << x) == 0 and need_other & ~(1 << y) == 0
                   for x in range(2) for y in range(2))

    @lru_cache(maxsize=None)
    def join(groups):
        for at, (marks, low, _) in enumerate(groups):
            required = requires(marks, low)
            if required:
                first = required & -required
                options = [(at, j) for j, (other_marks, _, _) in enumerate(groups) if other_marks & first]
                break
        else:
            conflicts = []
            for i, support in enumerate(chosen):
                mark = 1 << i
                overfull = {j for j, (_, low, _) in enumerate(groups) if (low & support).bit_count() > 2}
                excess = len(overfull)
                for bit, degree in crossings[i]:
                    retained = {j for j, (marks, low, _) in enumerate(groups)
                                if not marks & mark and low & (mark | bit) == mark | bit}
                    contribution = max(0, degree + len(retained) - 2) - max(0, degree - 2)
                    if contribution:
                        excess += contribution
                        overfull.update(retained)
                if excess > slack[i]:
                    conflicts.append((mark, tuple(sorted(overfull))))
            if conflicts:
                mark, contributors = min(conflicts, key=lambda entry: len(entry[1]))
                options = list(combinations(contributors, 2)) + [(u, j) for u in contributors
                           for j, (marks, _, _) in enumerate(groups) if marks & mark]
            else:
                for v in vertices(pure):
                    through = [j for j, (_, low, _) in enumerate(groups) if low & (1 << v)]
                    if len(through) > lows[v]:
                        options = list(combinations(through[:lows[v] + 1], 2))
                        break
                else:
                    return True

        for i, j in options:
            if i == j:
                continue
            combined = merge(groups[i], groups[j])
            if combined is None:
                continue
            others = [part for k, part in enumerate(groups) if k not in (i, j)]
            if join(tuple(sorted((*others, combined)))):
                return True
        return False

    def search(current):
        current = list(current)
        while True:
            old = tuple(len(row) for row in current)
            for i in marks:
                current[i] = tuple(s for s in current[i] if all(
                    any(compatible(i, s, j, t) for t in current[j]) for j in marks if j != i))
                if not current[i]:
                    return False
            if all(before == len(row) for before, row in zip(old, current)):
                break
        branch = min((i for i in marks if len(current[i]) > 1),
                     key=lambda i: len(current[i]), default=None)
        if branch is None:
            return join(tuple(sorted(event for row in current for event in row[0])))
        return any(search(tuple((s,) if i == branch else row for i, row in enumerate(current)))
                   for s in current[branch])

    return search(tuple(variants))


def run(kind, first, last):
    stats, cut_stats = Counter(), Counter()
    root_lows, cut_count = ROOTS[kind]
    known_a = 1 << 7 if kind == 'A' else 0
    root = Support(ROOT, (ROOT & X_MASK) | known_a, known_a, 0, 0)
    for index, (partial, root_slack) in enumerate(cuts(10, root_lows, cut_stats), 1):
        if not first <= index <= last:
            continue
        stats['cuts'] += 1
        assert root_slack == 0
        for adjacency in completions(partial):
            stats['graphs'] += 1
            if stats['graphs'] % 100000 == 0:
                print('progress', kind, first, last, dict(stats), flush=True)
            degrees = tuple(row.bit_count() for row in adjacency)
            if any(adjacency[v] & X_MASK and degrees[v] not in ALLOWED_DEGREES for v in G):
                stats['terminal'] += 1
                continue
            domains = [(root,)]
            for mark in X[1:]:
                choices = tuple(s for s in terminal_options(adjacency, degrees, mark,
                                                            4 if mark <= 5 else 5)
                                if compatible(0, root, mark, s))
                if not choices:
                    stats['terminal'] += 1
                    break
                domains.append(choices)
            else:
                stats['full_local'] += 1
                for supports in compatible_supports(domains):
                    stats['compatible'] += 1
                    label_domains = c_domains(degrees, supports)
                    if not all(label_domains):
                        stats['type'] += 1
                        continue
                    minimum = tuple(min(d) for d in label_domains)
                    exclusive = sum(2 + sum(8 - minimum[v] for v in vertices(s.mask)) for s in supports)
                    if sum(minimum) + 4 * exclusive > 265:
                        stats['weighted'] += 1
                        continue
                    if not discarded_pairing(adjacency, supports, tuple(max(d) for d in label_domains)):
                        stats['discarded'] += 1
                        continue
                    stats['witness_candidates'] += 1
                    for lows in product(*label_domains):
                        reason, weight = PureXProjection(adjacency, lows, supports, single_witness=kind == 'A').classify(
                            lows, foreign_cover=True)
                        stats['projection_' + reason] += 1
                        if reason == 'survives':
                            raise ValueError(('Unexpected full projection', index, tuple(adjacency),
                                              lows, supports, weight))
    if cut_stats['cuts'] != cut_count:
        raise ValueError(('Unexpected cut count', kind, dict(cut_stats)))
    if first == 1 and last >= cut_count:
        census = stats.copy()
        if kind == 'A':
            label_counts = [key for key in census if key.startswith('projection_')]
            census['projection_labels'] = sum(census.pop(key) for key in label_counts)
        if census != EXPECTED[kind]:
            raise ValueError(('Unexpected replay census', kind, dict(stats)))
    print(json.dumps(dict(root=kind, first=first, last=last, **stats, survivors=0), sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=ROOTS)
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--last', type=int, default=100000)
    args = parser.parse_args()
    run(args.kind, args.first, args.last)
