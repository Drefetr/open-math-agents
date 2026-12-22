"""Replay maximum width three for seven X with no lower eight-spoke high."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67FourteenHighSevenXSoleVBroad import Support, compatible, compatible_supports, make_row_maps
from Order67FourteenHighSevenXNoLowerSix import discarded_pairing
from Order67TerminalScreen import ALL, Projection, vertices


X = tuple(range(7))
G = tuple(range(7, 14))
H = X + G
X_MASK = (1 << 7) - 1
TYPES = {'A': (3, 7), 'D': (4, 6)}
PROFILES = {'3AAA': (3, 'AAA', 1), '3AAD': (3, 'AAD', 0), '2AAAA': (2, 'AAAA', 0)}
ROWS = {(width, tuple(TYPES[k][0] for k in types)): sigma for width, types, sigma in PROFILES.values()}
ROOTS = ('3AAA', '3AAD')
EXPECTED = {
    '3AAA': (dict(row_patterns=2, column_normalized=153462, cuts=4833, graphs=110571,
                  terminal=109926, full_local=645, compatible=1007, discarded=718,
                  witness_assignments=289),
             dict(terminal=3307, incidence=2393, optimistic_terminal=30)),
    '3AAD': (dict(row_patterns=1, column_normalized=39566, cuts=3701, graphs=35619,
                  terminal=35373, full_local=246, compatible=400, discarded=211,
                  witness_assignments=189),
             dict(terminal=3305, incidence=1855, optimistic_terminal=9)),
}
PAIR_CHOICES = tuple(tuple(sum(1 << i for i in pick) for pick in combinations(range(6), size))
                     for size in range(3))


def mask_of(indices):
    return sum(1 << v for v in indices)


def root_cuts(profile, counts):
    width, types, shortage = PROFILES[profile]
    positives = G[:len(types)]
    chosen = (*X[1:1 + width], *positives)
    mask = mask_of(chosen)
    good = (mask & X_MASK) | mask_of(v for v, kind in zip(positives, types) if kind == 'A')
    support = Support(mask, good, 0, 0, 0)
    row_degrees = (2,) * width + tuple(TYPES[k][0] for k in types)
    groups = ((0,), X[width + 1:], G[len(types):])
    outside = sum(groups, ())
    maps = make_row_maps('X' * width + types)

    for x_cross, generic_cross in product(combinations_with_replacement(range(3), len(groups[1])),
                                           combinations_with_replacement(range(3), len(groups[2]))):
        crossing = (2, *x_cross, *generic_cross)
        if sum(2 - c for c in crossing) != shortage:
            continue
        assert sum(crossing) == sum(row_degrees)
        counts['row_patterns'] += 1
        blocks = []
        at = 0
        for group in groups:
            for i in range(len(group)):
                if i == 0 or crossing[at] != crossing[at - 1]:
                    blocks.append([])
                blocks[-1].append(at)
                at += 1
        previous = {b: a for group in blocks for a, b in zip(group, group[1:])}

        def fill(at, remaining, rows):
            if at == len(outside):
                assert not any(remaining)
                counts['column_normalized'] += 1
                for transform in maps:
                    image = tuple(mask for group in blocks
                                  for mask in sorted(transform[rows[i]] for i in group))
                    if image < rows:
                        return
                adj = [0] * len(H)
                for v, row in zip(outside, rows):
                    for i in vertices(row):
                        w = chosen[i]
                        adj[v] |= 1 << w
                        adj[w] |= 1 << v
                counts['cuts'] += 1
                yield adj, support, outside
                return
            minimum = rows[previous[at]] if at in previous else 0
            possible = mask_of(i for i, d in enumerate(remaining) if d)
            for row in PAIR_CHOICES[crossing[at]]:
                if row < minimum or row & ~possible:
                    continue
                left = tuple(d - bool(row & (1 << i)) for i, d in enumerate(remaining))
                if max(left) <= len(outside) - at - 1:
                    yield from fill(at + 1, left, (*rows, row))

        yield from fill(0, row_degrees, ())


def completions(adj, outside):
    remaining = [2 - adj[v].bit_count() if v in X else -1 for v in H]
    edges = tuple((u, v) for u, v in combinations(outside, 2)
                  if remaining[u] and remaining[v] and not adj[u] & adj[v])
    possible = [0] * len(H)
    for u, v in edges:
        possible[u] += 1
        possible[v] += 1

    def fill(at):
        if at == len(edges):
            if all(remaining[v] == 0 for v in X):
                yield adj
            return
        u, v = edges[at]
        possible[u] -= 1
        possible[v] -= 1
        if remaining[u] <= possible[u] and remaining[v] <= possible[v]:
            yield from fill(at + 1)
        if remaining[u] and remaining[v] and not adj[u] & adj[v]:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            for w in (u, v):
                if remaining[w] > 0:
                    remaining[w] -= 1
            yield from fill(at + 1)
            for w in (u, v):
                if remaining[w] >= 0:
                    remaining[w] += 1
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
        possible[u] += 1
        possible[v] += 1

    yield from fill(0)


def terminal_options(adj, degrees, mark):
    old = adj[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adj[v]
    available = ALL ^ blocked
    old_x = (old & X_MASK).bit_count()
    for width in (2, 3):
        for new_x in combinations(vertices(available & X_MASK), width - old_x):
            x_mask = mask_of(new_x)
            if any(adj[v] & x_mask for v in new_x):
                continue
            banned = 0
            for v in new_x:
                banned |= adj[v]
            for new_g in combinations(vertices(available & ~X_MASK & ~banned), 4 - len(new_x)):
                generic_mask = mask_of(new_g)
                if any(adj[v] & generic_mask for v in new_g):
                    continue
                mask = old | x_mask | generic_mask
                generics = tuple(vertices(mask & ~X_MASK))
                sigma = ROWS.get((width, tuple(sorted(degrees[v] for v in generics))))
                if sigma is None:
                    continue
                contacts = tuple((adj[v] & mask).bit_count() for v in vertices(ALL ^ mask ^ (1 << mark)))
                if max(contacts) > 2 or sum(2 - c for c in contacts) != sigma:
                    continue
                good = (mask & X_MASK) | mask_of(v for v in generics if degrees[v] == 3)
                yield Support(mask, good, 0, 0, 0)


def labeling_domains(degrees, supports):
    used = 0
    for support in supports:
        used |= support.mask
    known = (8,) * len(X) + tuple(10 - degrees[v] if used & (1 << v) else -1 for v in G)
    domains = tuple((known[v],) if known[v] >= 0 else
                    tuple(c for c in range(8) if 6 <= degrees[v] + c <= 10) for v in H)
    return known, domains


def screen_labels(adj, supports, known, domains, counts):
    masks = tuple(option.mask for option in supports)
    screen = Projection(adj, known, masks)
    screen.domains = domains
    if not screen.optimistic_at(v for v, value in enumerate(known) if value >= 0):
        counts['optimistic_terminal'] += 1
        return
    for labels in screen.labels():
        verdict, weight = screen.classify(labels, foreign_cover=True)
        counts[verdict] += 1
        if verdict == 'survives':
            raise ValueError(f'Surviving graph {adj}, supports {masks}, lows {labels}, weight {weight}')


def run(profile, trace):
    raw = Counter()
    labels = Counter()
    shapes = Counter()
    for partial, root, outside in root_cuts(profile, raw):
        for adj in completions(partial, outside):
            raw['graphs'] += 1
            if trace and raw['graphs'] % 5000 == 0:
                print(json.dumps({'root': profile, 'progress': raw, 'labels': labels}), flush=True)
            degrees = tuple(row.bit_count() for row in adj)
            domains = [(root,)]
            for mark in X[1:]:
                options = tuple(s for s in terminal_options(adj, degrees, mark) if compatible(0, root, mark, s))
                if not options:
                    raw['terminal'] += 1
                    break
                domains.append(options)
            else:
                raw['full_local'] += 1
                for supports in compatible_supports(domains):
                    raw['compatible'] += 1
                    known, labels_domain = labeling_domains(degrees, supports)
                    if not all(labels_domain):
                        raw['empty_labels'] += 1
                        continue
                    largest = tuple(max(domain) for domain in labels_domain)
                    first = sum(min(domain) for domain in labels_domain)
                    exclusive = sum(2 + sum(8 - largest[v] for v in vertices(s.mask)) for s in supports)
                    if first + 4 * exclusive > 265:
                        raw['weighted'] += 1
                        continue
                    if not discarded_pairing(adj, supports, largest):
                        raw['discarded'] += 1
                        continue
                    raw['witness_assignments'] += 1
                    support_set = {s.mask for s in supports}
                    widths = tuple(sorted((s & X_MASK).bit_count() for s in support_set))
                    shapes[str(widths)] += 1
                    screen_labels(adj, supports, known, labels_domain, labels)
    if (dict(raw), dict(labels)) != EXPECTED[profile] or shapes != {'(3, 3)': raw['witness_assignments']}:
        raise ValueError(f'Unexpected replay counts for {profile}: {raw}, {labels}, {shapes}')
    print(json.dumps({'root': profile, **raw, 'shapes': shapes, 'labels': labels, 'survivors': 0}),
          flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', choices=ROOTS)
    parser.add_argument('--trace', action='store_true')
    args = parser.parse_args()
    for root in (args.root,) if args.root else ROOTS:
        run(root, args.trace)
