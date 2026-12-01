"""Replay AA:2 and AD:1 among seven X without C or lower eights."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json
from Order67FourteenHighSevenXNoLowerFive import PureXProjection
from Order67FourteenHighSevenXNoLowerSix import discarded_pairing
from Order67FourteenHighSevenXSoleVBroad import Support, compatible, compatible_supports, make_row_maps, mask_of
from Order67TerminalScreen import ALL, RESIDUAL, vertices

X = tuple(range(7))
G = tuple(range(7, 14))
X_MASK = (1 << 7) - 1
OUTSIDE_X = (5, 6)
OUTSIDE_G = (9, 10, 11, 12, 13)
CHOSEN = (1, 2, 3, 4, 7, 8)
OMITTED = (0, *OUTSIDE_X, *OUTSIDE_G)
ROOTS = {'AA:2': ('AA', (3, 3)), 'AD:1': ('AD', (3, 4))}
EXPECTED_CUTS = {
    'AA:2': dict(row_patterns=5, column_normalized=147714, cuts=3808),
    'AD:1': dict(row_patterns=2, column_normalized=67417, cuts=3367),
}
EXPECTED = {
    'AA:2': dict(cuts=3808, graphs=232259, no_local=228061, local=4198, compatible=10966,
                 foreign_precheck=388, generic_precheck=10336, discarded=18, witness=224,
                 projection_incidence=3444, projection_terminal=1456, projection_cover=90),
    'AD:1': dict(cuts=3367, graphs=81465, no_local=80299, local=1166, compatible=1762,
                 fixed_generic_labels=10002, foreign_precheck=63, discarded=1001, witness=698,
                 projection_incidence=2994, singleton_incidence=16, projection_terminal=29347,
                 projection_cover=14),
}
HITS = tuple(tuple(mask_of(row) for row in combinations(range(6), size)) for size in range(3))


def root_cuts(profile, stats):
    types, degree = ROOTS[profile]
    needs = (2, 2, 2, 2, *degree)
    row_maps = make_row_maps('XXXX' + types)
    root_mask = mask_of(CHOSEN)
    root_a = mask_of(v for v, kind in zip(CHOSEN[4:], types) if kind == 'A')
    root = Support(root_mask, (root_mask & X_MASK) | root_a, root_a, 0, 0)
    for x_counts, generic_counts in product(combinations_with_replacement(range(3), 2),
                                            combinations_with_replacement(range(3), 5)):
        crossing = (2, *x_counts, *generic_counts)
        if sum(crossing) != sum(needs):
            continue
        stats['row_patterns'] += 1
        blocks = []
        for at in range(len(OMITTED)):
            if at in (0, 1, 3) or crossing[at] != crossing[at-1]:
                blocks.append([])
            blocks[-1].append(at)
        previous = {b: a for block in blocks for a, b in zip(block, block[1:])}

        def fill(at, remaining, rows):
            if at == len(OMITTED):
                assert not any(remaining)
                stats['column_normalized'] += 1
                for transform in row_maps:
                    alternate = tuple(row for block in blocks
                                      for row in sorted(transform[rows[i]] for i in block))
                    if alternate < rows:
                        return
                adjacency = [0] * 14
                for v, row in zip(OMITTED, rows):
                    for i in vertices(row):
                        w = CHOSEN[i]
                        adjacency[v] |= 1 << w
                        adjacency[w] |= 1 << v
                stats['cuts'] += 1
                yield adjacency, root
                return
            minimum = rows[previous[at]] if at in previous else 0
            available = mask_of(i for i, need in enumerate(remaining) if need)
            for row in HITS[crossing[at]]:
                if row < minimum or row & ~available:
                    continue
                after = tuple(d - bool(row & (1 << i)) for i, d in enumerate(remaining))
                if max(after) <= len(OMITTED) - at - 1:
                    yield from fill(at + 1, after, rows + (row,))

        yield from fill(0, needs, ())


def outside_x_edges(adjacency):
    left = tuple(v for v in OUTSIDE_X for _ in range(2 - adjacency[v].bit_count()))
    if not left:
        yield ()
    elif len(left) == 1:
        yield from (((left[0], w),) for w in OUTSIDE_G if not adjacency[left[0]] & adjacency[w])
    else:
        u, v = left
        if u != v and not adjacency[u] & adjacency[v]:
            yield ((u, v),)
        for a, b in product(OUTSIDE_G, repeat=2):
            if u == v and a >= b:
                continue
            if not adjacency[u] & adjacency[a] and not adjacency[v] & adjacency[b]:
                yield ((u, a), (v, b))


def completions(adjacency):
    for forced in outside_x_edges(adjacency):
        for a, b in forced:
            adjacency[a] |= 1 << b
            adjacency[b] |= 1 << a
        live = tuple(v for v in OUTSIDE_G if adjacency[v] & X_MASK)
        degree = [row.bit_count() for row in adjacency]
        edges = tuple((a, b) for a, b in combinations(OUTSIDE_G, 2)
                      if not adjacency[a] & adjacency[b] and
                      (a not in live or degree[a] < 4) and (b not in live or degree[b] < 4))
        remaining = [0] * 14
        for a, b in edges:
            remaining[a] += 1
            remaining[b] += 1

        def fill(at):
            if at == len(edges):
                if all(3 <= degree[v] <= 4 for v in live):
                    yield tuple(adjacency), tuple(degree)
                return
            a, b = edges[at]
            remaining[a] -= 1
            remaining[b] -= 1
            if all(v not in live or degree[v] + remaining[v] >= 3 for v in (a, b)):
                yield from fill(at + 1)
            if (not adjacency[a] & adjacency[b] and
                    all(v not in live or degree[v] < 4 for v in (a, b))):
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
                degree[a] += 1
                degree[b] += 1
                yield from fill(at + 1)
                degree[a] -= 1
                degree[b] -= 1
                adjacency[a] ^= 1 << b
                adjacency[b] ^= 1 << a
            remaining[a] += 1
            remaining[b] += 1

        if all(degree[v] <= 4 and degree[v] + remaining[v] >= 3 for v in live):
            yield from fill(0)
        for a, b in forced:
            adjacency[a] ^= 1 << b
            adjacency[b] ^= 1 << a


def terminal_options(adjacency, a_mask, d_mask, mark):
    old = adjacency[mark]
    unavailable = old | (1 << mark)
    for v in vertices(old):
        unavailable |= adjacency[v]
    available = ALL ^ unavailable
    available_x = tuple(vertices(available & X_MASK))
    available_g = available & (a_mask | d_mask)
    old_x = (old & X_MASK).bit_count()
    old_d = (old & d_mask).bit_count()
    for width in range(max(2, old_x), 5):
        if old_d and width == 2:
            continue
        for added_x in combinations(available_x, width - old_x):
            xmask = mask_of(added_x)
            if any(adjacency[v] & xmask for v in added_x):
                continue
            pool = available_g & (~d_mask if old_d or width == 2 else ALL)
            for v in added_x:
                pool &= ~adjacency[v]
            for added_g in combinations(vertices(pool), 4 - len(added_x)):
                gmask = mask_of(added_g)
                if (gmask & d_mask).bit_count() + old_d > 1:
                    continue
                if any(adjacency[v] & gmask for v in added_g):
                    continue
                support = old | xmask | gmask
                # At exact grade 60, the deficit determines total shortage
                # once no unmarked omission exceeds two.
                if any((adjacency[v] & support).bit_count() > 2
                       for v in vertices(ALL ^ support ^ (1 << mark))):
                    continue
                good = support & (X_MASK | a_mask)
                yield Support(support, good, support & a_mask, 0, 0)


def low_domains(adjacency, degree, supports):
    used = 0
    for v in X:
        used |= adjacency[v] & ~X_MASK
    for row in supports:
        used |= row.mask & ~X_MASK
    lows = [(8,)] * len(X)
    for v in G:
        h = degree[v]
        if used & (1 << v):
            lows.append((10 - h,))
        else:
            lows.append(tuple(range(max(0, 6 - h), min(7, 10 - h) + 1)))
    return lows


def optimistic_generics(projection, domains, x_exclusive):
    upper = tuple(max(d) for d in domains)
    b, grades, deficits = projection._support_values(upper)
    extra = 0
    for mark in G:
        if len(domains[mark]) != 1 or b[mark] < 7:
            continue
        bounds = []
        for n, support, retained, bound in projection._terminal_options(mark, b, upper, grades, deficits):
            if n in RESIDUAL:
                demand = sum(max(0, f - (14 - n) * bool(support & (1 << w)))
                             for w, f in enumerate(x_exclusive))
                capacity = 5 * (n - support.bit_count()) - retained + RESIDUAL[n]
                if demand > capacity:
                    continue
            bounds.append(bound)
        if not bounds:
            return False
        extra += min(bounds)
    return sum(min(d) for d in domains) + 4 * (sum(x_exclusive) + extra) <= 265


def run(profile, first, last):
    stats = Counter()
    root_stats = Counter()
    for index, (partial, root) in enumerate(root_cuts(profile, root_stats), 1):
        if not first <= index <= last:
            continue
        stats['cuts'] += 1
        for adjacency, degree in completions(partial):
            stats['graphs'] += 1
            a_mask = mask_of(v for v in G if degree[v] == 3)
            d_mask = mask_of(v for v in G if degree[v] == 4)
            options = [(root,)]
            for mark in X[1:]:
                choices = tuple(s for s in terminal_options(adjacency, a_mask, d_mask, mark)
                                if compatible(0, root, mark, s))
                if not choices:
                    stats['no_local'] += 1
                    break
                options.append(choices)
            else:
                stats['local'] += 1
                for supports in compatible_supports(options):
                    stats['compatible'] += 1
                    domains = low_domains(adjacency, degree, supports)
                    if not all(domains):
                        stats['type'] += 1
                        continue
                    if profile == 'AD:1':
                        stats['fixed_generic_labels'] += sum(len(domains[v]) == 1 for v in G)
                    minimum = tuple(min(d) for d in domains)
                    exclusive = tuple(2 + sum(8 - minimum[v] for v in vertices(s.mask))
                                      for s in supports)
                    total = sum(exclusive)
                    if sum(minimum) + 4*total > 265 or any(
                        total - f > 27 + 2*(s.mask & X_MASK).bit_count()
                        for s, f in zip(supports, exclusive)
                    ):
                        stats['foreign_precheck'] += 1
                        continue
                    projection = None
                    if profile == 'AA:2':
                        projection = PureXProjection(adjacency, minimum, supports, single_witness=True)
                        if not optimistic_generics(projection, domains, exclusive):
                            stats['generic_precheck'] += 1
                            continue
                    if not discarded_pairing(adjacency, supports, tuple(max(d) for d in domains)):
                        stats['discarded'] += 1
                        continue
                    stats['witness'] += 1
                    if projection is None:
                        projection = PureXProjection(adjacency, minimum, supports, single_witness=True)
                    for lows in product(*domains):
                        # Every chosen A already has its fixed label, so the saved X
                        # witness pairs are unchanged. Only generic probes can choose
                        # an A whose label varies across these assignments.
                        projection.low_pure = X_MASK | mask_of(v for v in G if degree[v] == 3 and lows[v] == 7)
                        reason, weight = projection.classify(lows, foreign_cover=True)
                        stats['projection_' + reason] += 1
                        if profile == 'AD:1' and all(len(d) == 1 for d in domains):
                            stats['singleton_' + reason] += 1
                        if reason == 'survives':
                            raise ValueError(('Unexpected projection', index, adjacency, supports, lows, weight))
        if stats['cuts'] % 50 == 0:
            print('progress', profile, first, last, dict(stats), flush=True)
    if root_stats != EXPECTED_CUTS[profile]:
        raise ValueError(('Unexpected cut census', profile, dict(root_stats)))
    if first == 1 and last >= EXPECTED_CUTS[profile]['cuts'] and stats != EXPECTED[profile]:
        raise ValueError(('Unexpected replay census', profile, dict(stats)))
    print(json.dumps(dict(root=profile, first=first, last=last, **stats, survivors=0), sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=ROOTS)
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--last', type=int)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else ROOTS:
        last = args.last if args.last is not None else EXPECTED_CUTS[profile]['cuts']
        run(profile, args.first, last)
