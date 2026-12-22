"""Six-X cut screen, using the order-67 ordered discarded-low verifier."""

from collections import Counter
import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json

from Order67FourteenHighSevenXSoleVBroad import Support, compatible_supports, make_row_maps
from Order67TerminalScreen import ALL, vertices

X = tuple(range(7))
G = tuple(range(7, 14))
X_MASK = (1 << 7) - 1
ROOT = X_MASK ^ 1
ROOT_SUPPORT = Support(ROOT, ROOT, 0, 0, 0)
PROFILE_ROWS = {
    (3, (3, 3, 3)): (1, 0),
    (3, (3, 3, 4)): (0, 0),
    (3, (3, 3, 5)): (0, 1),
    (3, (2, 3, 5)): (0, 0),
    (2, (3, 3, 3, 3)): (0, 0),
}
FIXED_LOWS = {2: 7, 3: 7, 4: 6, 5: 6}
EXPECTED_CUTS = dict(row_patterns=3, column_normalized=8175, cuts=34)
EXPECTED = dict(cuts=34, graphs=1078966, terminal=1078884, full_local=82,
                compatible=1522, discarded=1522)
ROW_MAPS = make_row_maps('XXXXXX')
HITS = tuple(tuple(sum(1 << i for i in group)
                   for group in combinations(range(6), d)) for d in range(3))
OMITTED = (0, *G)


def mask_of(indices):
    return sum(1 << v for v in indices)


def root_cuts(stats):
    for generic_crossings in combinations_with_replacement(range(3), 7):
        if sum(generic_crossings) != 10:
            continue
        stats['row_patterns'] += 1
        crossings = (2, *generic_crossings)
        blocks = [(0,)] + [tuple(i for i in range(1, 8) if crossings[i] == d)
                          for d in range(3)]
        previous = {b: a for block in blocks for a, b in zip(block, block[1:])}

        def fill(at, remaining, rows):
            if at == len(OMITTED):
                assert not any(remaining)
                stats['column_normalized'] += 1
                for transform in ROW_MAPS:
                    alternate = tuple(row for block in blocks
                                      for row in sorted(transform[rows[i]] for i in block))
                    if alternate < rows:
                        return
                adjacency = [0] * 14
                for v, row in zip(OMITTED, rows):
                    for j in vertices(row):
                        w = X[j + 1]
                        adjacency[v] |= 1 << w
                        adjacency[w] |= 1 << v
                stats['cuts'] += 1
                yield adjacency
                return
            minimum = rows[previous[at]] if at in previous else 0
            possible = mask_of(i for i, d in enumerate(remaining) if d)
            for row in HITS[crossings[at]]:
                if row < minimum or row & ~possible:
                    continue
                left = tuple(d - bool(row & (1 << i)) for i, d in enumerate(remaining))
                if max(left) <= len(OMITTED) - at - 1:
                    yield from fill(at + 1, left, rows + (row,))

        yield from fill(0, (2,) * 6, ())


def completions(adjacency):
    edges = tuple((u, v) for u, v in combinations(G, 2) if not adjacency[u] & adjacency[v])

    def fill(at):
        if at == len(edges):
            yield adjacency
            return
        u, v = edges[at]
        yield from fill(at + 1)
        if not adjacency[u] & adjacency[v]:
            adjacency[u] |= 1 << v
            adjacency[v] |= 1 << u
            yield from fill(at + 1)
            adjacency[u] ^= 1 << v
            adjacency[v] ^= 1 << u

    yield from fill(0)


def terminal_options(adjacency, degrees, mark):
    old = adjacency[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adjacency[v]
    options = ALL ^ blocked
    old_x = (old & X_MASK).bit_count()
    available_x = tuple(vertices(options & X_MASK))
    available_g = tuple(vertices(options & ~X_MASK))
    for width in (2, 3):
        for new_x in combinations(available_x, width - old_x):
            new_x_mask = mask_of(new_x)
            if width == 3 and not ((old | new_x_mask) & 1):
                continue
            if any(adjacency[v] & new_x_mask for v in new_x):
                continue
            blocked_generics = 0
            for v in new_x:
                blocked_generics |= adjacency[v]
            generics = tuple(v for v in available_g if not (blocked_generics & (1 << v)))
            for new_g in combinations(generics, 4 - len(new_x)):
                new_g_mask = mask_of(new_g)
                if any(adjacency[v] & new_g_mask for v in new_g):
                    continue
                support = old | new_x_mask | new_g_mask
                types = tuple(sorted(degrees[v] for v in vertices(support & ~X_MASK)))
                limits = PROFILE_ROWS.get((width, types))
                if limits is None:
                    continue
                crossed = tuple((adjacency[v] & support).bit_count()
                                for v in vertices(ALL ^ support ^ (1 << mark)))
                if (sum(max(0, 2-d) for d in crossed), sum(max(0, d-2) for d in crossed)) != limits:
                    continue
                good = (support & X_MASK) | mask_of(v for v in vertices(support & ~X_MASK)
                                                  if degrees[v] in (3, 5))
                yield Support(support, good, 0, 0, 0)


def possible_labels(adjacency, degrees, supports):
    generics = 0
    for option in supports:
        generics |= option.mask & ~X_MASK
    possible = (8,) * len(X) + tuple(
        FIXED_LOWS[degrees[v]] if generics & (1 << v) else max(
            (c for c in range(8) if 6 <= degrees[v]+c <= 11 and
             (degrees[v]+c < 11 or c == 6)), default=-1) for v in G)
    if min(possible) < 0:
        return None
    return possible


def discarded_pairing(adjacency, supports, lows):
    """Test the ordered low events with zero remaining excess at all seven marks."""
    chosen = tuple(s.mask for s in supports)
    pure = 0
    for option in supports:
        assert option.slack == 0
        pure |= option.good
    crossings = tuple(tuple((1 << v, (adjacency[v] & support).bit_count())
                            for v in vertices(ALL ^ support ^ (1 << mark)))
                      for mark, support in enumerate(chosen))
    saturated = tuple(sum(bit for bit, degree in column if degree >= 2) for column in crossings)
    shortages = tuple(tuple((bit, 2 - degree) for bit, degree in column if degree < 2)
                      for column in crossings)

    @lru_cache(maxsize=None)
    def permitted(low):
        return (low.bit_count() <= 5 and all((low & support).bit_count() <= 2 for support in chosen)
                and not any(adjacency[v] & low for v in vertices(low)))

    @lru_cache(maxsize=None)
    def requires(marks, low):
        return mask_of(v for v in vertices((low & X_MASK) ^ marks)
                       if (chosen[v] | saturated[v]) & low)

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
            for i, missing in enumerate(shortages):
                mark = 1 << i
                for bit, capacity in missing:
                    retained = [j for j, (marks, low, _) in enumerate(groups)
                                if not marks & mark and low & (mark | bit) == mark | bit]
                    if len(retained) > capacity:
                        conflicts.append((mark, retained[:capacity + 1]))
            if conflicts:
                mark, retained = min(conflicts, key=lambda row: len(row[1]))
                options = list(combinations(retained, 2)) + [(u, j) for u in retained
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
            parts = merge(groups[i], groups[j])
            if parts is None:
                continue
            others = [r for k, r in enumerate(groups) if k not in (i, j)]
            if join(tuple(sorted((*others, parts)))):
                return True
        return False

    def search(current):
        current = list(current)
        while True:
            old = [len(row) for row in current]
            for i in X:
                current[i] = tuple(s for s in current[i] if all(
                    any(compatible(i, s, j, t) for t in current[j]) for j in X if j != i))
                if not current[i]:
                    return False
            if all(before == len(row) for before, row in zip(old, current)):
                break
        branch = min((i for i in X if len(current[i]) > 1),
                     key=lambda i: len(current[i]), default=None)
        if branch is None:
            return join(tuple(sorted(low for row in current for low in row[0])))
        return any(search(tuple((s,) if i == branch else row for i, row in enumerate(current)))
                   for s in current[branch])

    return search(tuple(variants))


def run(first, last):
    stats = Counter()
    cut_stats = Counter()
    for index, partial in enumerate(root_cuts(cut_stats), 1):
        if not first <= index <= last:
            continue
        stats['cuts'] += 1
        for adjacency in completions(partial):
            stats['graphs'] += 1
            if stats['graphs'] % 50000 == 0:
                print('progress', dict(stats), flush=True)
            degrees = tuple(row.bit_count() for row in adjacency)
            domains = [(ROOT_SUPPORT,)]
            for mark in X[1:]:
                options = tuple(terminal_options(adjacency, degrees, mark))
                if not options:
                    stats['terminal'] += 1
                    break
                domains.append(options)
            else:
                stats['full_local'] += 1
                for supports in compatible_supports(domains):
                    stats['compatible'] += 1
                    lows = possible_labels(adjacency, degrees, supports)
                    if lows is None:
                        stats['type'] += 1
                        continue
                    # Even under the largest generic labels, the fixed X rows
                    # certify their exclusive-low count exactly from delta.
                    named_low = sum(lows[v] for v in X)
                    used = 0
                    for option in supports:
                        used |= option.mask & ~X_MASK
                    known = named_low + sum(lows[v] for v in vertices(used))
                    lower = sum(max(0, 6-degrees[v]) for v in G if not used & (1 << v))
                    exclusive = sum(2 + sum(8-lows[v] for v in vertices(s.mask)) for s in supports)
                    if known + lower + 4*exclusive > 265:
                        stats['weighted'] += 1
                        continue
                    if not discarded_pairing(adjacency, supports, lows):
                        stats['discarded'] += 1
                        continue
                    stats['witness_survivors'] += 1
                    raise ValueError(('Unexpected grouping', tuple(adjacency), supports, lows))
        if stats['cuts'] % 10 == 0:
            print('progress', dict(stats), flush=True)
    if cut_stats != EXPECTED_CUTS or first == 1 and last == 34 and stats != EXPECTED:
        raise ValueError(('Unexpected census', dict(cut_stats), dict(stats)))
    print(json.dumps(dict(first=first, last=last, **stats, survivors=0), sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--last', type=int, default=34)
    args = parser.parse_args()
    run(args.first, args.last)
