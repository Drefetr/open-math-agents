"""Necessary high projections with seven X, no Y or lower eights, and a P."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json

from Order67TerminalScreen import ALL, Projection, vertices


X = tuple(range(7))
GENERIC = tuple(range(7, 13))
P = 13
X_MASK = (1 << 7) - 1
EXPECTED = dict(incidences=70893, x_terminal=18967, peer=15, eligible=108,
                labels=114, terminal=3, incidence=105, residual_shape=6)


def mask_of(indices):
    return sum(1 << v for v in indices)


def x_graphs():
    parts = tuple((n, False) for n in range(1, 8)) + tuple((n, True) for n in range(4, 8))
    for count in range(1, 8):
        for components in combinations_with_replacement(parts, count):
            if sum(n for n, _ in components) != 7 or sum(n // 2 for n, _ in components) > 2:
                continue
            adjacency = [0] * 14
            start = 0
            for n, cycle in components:
                edges = [(v, v + 1) for v in range(start, start + n - 1)]
                if cycle:
                    edges.append((start, start + n - 1))
                for a, b in edges:
                    adjacency[a] |= 1 << b
                    adjacency[b] |= 1 << a
                start += n
            yield adjacency


def incidences(adjacency):
    needs = tuple(2 - adjacency[v].bit_count() for v in X)
    columns = [0] * len(GENERIC)

    def fill(mark, groups):
        if mark == len(X):
            yield tuple(columns)
            return
        need = needs[mark]
        for counts in product(*(range(min(need, len(group)) + 1) for group in groups)):
            if sum(counts) != need:
                continue
            chosen = tuple(w for group, count in zip(groups, counts) for w in group[:count])
            if any(columns[w].bit_count() == 3 or columns[w] & adjacency[mark] for w in chosen):
                continue
            # Equal columns can be permuted before assigning their next row.
            split = tuple(part for group, count in zip(groups, counts)
                          for part in (group[:count], group[count:]) if part)
            for w in chosen:
                columns[w] |= 1 << mark
            yield from fill(mark + 1, split)
            for w in chosen:
                columns[w] ^= 1 << mark

    yield from fill(0, (tuple(range(len(GENERIC))),))


def terminal_options(adjacency, lows, mark):
    old = adjacency[mark]
    blocked = old | (1 << mark) | (1 << P)
    for v in vertices(old):
        blocked |= adjacency[v]
    for four in combinations(vertices(ALL ^ blocked), 4):
        extra = mask_of(four)
        if any(adjacency[v] & extra for v in four):
            continue
        support = old | extra
        if (support & X_MASK).bit_count() not in (4, 5):
            continue
        chosen = tuple(vertices(support))
        if any(lows[v] + adjacency[v].bit_count() != 10 for v in chosen):
            continue
        delta = sum(8 - lows[v] for v in chosen)
        crossings = tuple((adjacency[v] & support).bit_count()
                          for v in vertices(ALL ^ support ^ (1 << mark)))
        if max(crossings) <= 2 and delta + sum(2 - d for d in crossings) <= 4:
            yield support


def narrow_peers(options):
    while True:
        narrowed = []
        for mark, supports in enumerate(options):
            possible = frozenset(
                support for support in supports
                if all(any(not (support & (1 << peer) or other & (1 << mark))
                           or (support & other & X_MASK).bit_count() <= 2
                           for other in options[peer]) for peer in X if peer != mark))
            if not possible:
                return None
            narrowed.append(possible)
        if all(len(a) == len(b) for a, b in zip(options, narrowed)):
            return tuple(narrowed)
        options = narrowed


def residual_shape(adjacency, lows, options):
    centers = [v for v in X if (adjacency[v] & X_MASK).bit_count() == 2]
    if len(centers) != 1:
        return False
    center, = centers
    endpoints = adjacency[center]
    a, b = vertices(endpoints)
    isolates = X_MASK ^ endpoints ^ (1 << center)
    a0 = adjacency[a] ^ (1 << center)
    if adjacency[b] != a0 | (1 << center) or a0 & X_MASK:
        return False
    u = next(vertices(isolates))
    old_u = adjacency[u]
    pair_u = mask_of(v for v in vertices(isolates) if adjacency[v] == old_u)
    if pair_u.bit_count() != 2:
        return False
    pair_w = isolates ^ pair_u
    w, w_other = vertices(pair_w)
    old_w = adjacency[w]
    if adjacency[w_other] != old_w or (old_u | old_w) & X_MASK:
        return False
    old_a = a0 | old_u | old_w
    if old_a.bit_count() != 5 or any(lows[v] != 7 or adjacency[v].bit_count() != 3
                                     for v in vertices(old_a)):
        return False
    side_u = pair_w | endpoints | old_u
    side_w = pair_u | endpoints | old_w
    wide = isolates | (1 << center) | a0
    return (all(set(options[v]) == {wide} for v in (a, b))
            and all(set(options[v]) == {side_u} for v in vertices(pair_u))
            and all(set(options[v]) == {side_w} for v in vertices(pair_w))
            and set(options[center]) == {side_u, side_w})


def run():
    stats = Counter()
    for x_adjacency in x_graphs():
        for columns in incidences(x_adjacency):
            stats['incidences'] += 1
            if any(column.bit_count() == 1 for column in columns):
                continue  # An old generic must have grade ten.
            adjacency = x_adjacency.copy()
            adjacency[P] = mask_of(GENERIC)
            domains = [(8,)] * len(X)
            for v, column in zip(GENERIC, columns):
                adjacency[v] = column | (1 << P)
                for u in vertices(column):
                    adjacency[u] |= 1 << v
                domains.append((10 - adjacency[v].bit_count(),) if column else (5, 6, 7))
            domains.append((5,))
            upper = tuple(max(domain) for domain in domains)
            options = tuple(frozenset(terminal_options(adjacency, upper, mark)) for mark in X)
            if not all(options):
                stats['x_terminal'] += 1
                continue
            options = narrow_peers(options)
            if options is None:
                stats['peer'] += 1
                continue
            stats['eligible'] += 1
            for lows in product(*domains):
                stats['labels'] += 1
                reason, _ = Projection(adjacency, lows, options).classify(lows, foreign_cover=True)
                if reason != 'survives':
                    stats[reason] += 1
                    continue
                if not residual_shape(adjacency, lows, options):
                    raise ValueError(('Unexpected residual shape', adjacency, lows, options))
                stats['residual_shape'] += 1
    if stats != EXPECTED:
        raise ValueError(('Unexpected census', dict(stats)))
    print(json.dumps(stats, sort_keys=True))


if __name__ == '__main__':
    run()
