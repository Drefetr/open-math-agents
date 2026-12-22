"""Necessary high cuts at eleven X, no Y, with no lower eight or sole V."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from typing import NamedTuple


X = tuple(range(11))
OTHER = (11, 12, 13)
X_MASK = (1 << 11) - 1
ALL = (1 << 14) - 1
GENERIC_PAIRS = tuple(combinations(range(3), 2))
PERMUTATIONS = tuple(permutations(range(3)))
CYCLE = (-1, -1)


def mask(vertices):
    return sum(1 << v for v in vertices)


def vertices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def components(total, least=(1, -1, -1)):
    if not total:
        yield ()
    for size in range(least[0], total + 1):
        ends = GENERIC_PAIRS
        if size >= 3:
            ends = (*ends, (0, 0), (1, 1), (2, 2))
        if size >= 4:
            ends = (*ends, CYCLE)
        for a, b in ends:
            item = size, a, b
            if item < least:
                continue
            for rest in components(total-size, item):
                yield (item,) + rest


@cache
def map_shape(shape, permutation):
    return tuple(sorted((size, a, b) if a == -1 else
                        (size, *sorted((permutation[a], permutation[b])))
                        for size, a, b in shape))


def graphs():
    for shape in components(len(X)):
        copies = tuple(map_shape(shape, p) for p in PERMUTATIONS)
        if min(copies) != shape:
            continue
        symmetries = tuple(p for p, copy in zip(PERMUTATIONS, copies) if copy == shape)
        allowed = tuple((a, b) for a, b in GENERIC_PAIRS if (1, a, b) not in shape)
        for size in range(min(2, len(allowed)) + 1):
            for edges in combinations(allowed, size):
                if any(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges)) < edges
                       for p in symmetries):
                    continue
                graph = [0]*14

                def edge(a, b):
                    graph[a] |= 1 << b
                    graph[b] |= 1 << a

                for a, b in edges:
                    edge(OTHER[a], OTHER[b])
                start = 0
                for count, a, b in shape:
                    last = start + count - 1
                    for v in range(start, last):
                        edge(v, v+1)
                    if a == -1:
                        edge(start, last)
                    else:
                        edge(start, OTHER[a])
                        edge(last, OTHER[b])
                    start = last + 1
                if (not all(graph[i].bit_count() == 2 for i in X) or
                        any(graph[i] & graph[j] for i in range(14) for j in vertices(graph[i]))):
                    raise AssertionError((shape, edges))
                yield (shape, edges), tuple(graph)


def labels(high_degree):
    return tuple(c for c in range(9)
                 if 6 <= c+high_degree <= 11 and 2*c+high_degree <= 18
                 and (high_degree, c) not in ((0, 8), (2, 8), (4, 7))
                 and (c+high_degree < 11 or c == 6))


class Cut(NamedTuple):
    support: int
    marks: tuple
    excess: int
    shortage: int
    generic_shortage: int


def cuts(graph, n):
    for combo in combinations(range(14), n):
        support = mask(combo)
        if any(graph[v] & support for v in combo):
            continue
        cross = tuple((v, (graph[v] & support).bit_count()) for v in vertices(ALL ^ support))
        marks = tuple(v for v, degree in cross if v < 11 and degree == 2)
        if not marks:
            continue
        demand = sum(max(0, 2-degree) for _, degree in cross)
        surplus = sum(max(0, degree-2) for _, degree in cross)
        generic = sum(max(0, 2-degree) for v, degree in cross if v >= 11)
        yield Cut(support, marks, surplus, demand, generic)


class Option(NamedTuple):
    support: int
    retained: int
    low: int
    swaps: int
    exclusive: int
    cover: int
    cost: int


def domains(by_size, h, c):
    result = [[] for _ in X]
    for size, minimum, cap, retained, swaps, cover_base, cover_step in (
        (6, 60, 4, 6, 2, 27, 2), (7, 70, 0, 5, 3, 25, 1), (8, 75, 1, 5, 3, 20, 1),
    ):
        for row in by_size[size]:
            typed = tuple(v-11 for v in vertices(row.support & (ALL ^ X_MASK)))
            if size == 7 and typed:
                continue
            grade = 10*size + sum(h[j]+c[j]-10 for j in typed)
            delta = sum(8-c[j] for j in typed)
            low = min(grade-minimum-row.excess, cap-delta-row.shortage)
            if low >= 0:
                k = (row.support & X_MASK).bit_count()
                exclusive = retained - cap + delta
                cost = 2*retained-cap+delta+row.generic_shortage
                item = Option(row.support, retained, low, swaps, exclusive, cover_base+cover_step*k, cost)
                for i in row.marks:
                    result[i].append(item)
    return tuple(tuple(row) for row in result)


def low_good(h, c):
    kinds = tuple((d+v, v) for d, v in zip(h, c))
    good = {(9, 8)}
    if (11, 6) not in kinds:
        good.add((10, 7))
    return X_MASK | mask(11+i for i, kind in enumerate(kinds) if kind in good)


def joint(choices, good, exclusive_cap):
    @cache
    def compatible(i, a, j, b):
        common = (a.support & b.support & good).bit_count()
        return (not a.support & (1 << j) or common <= a.low + b.swaps) and (
                not b.support & (1 << i) or common <= b.low + a.swaps)

    def search(current, chosen, exclusive, cost, cover):
        if not current:
            return chosen if exclusive <= cover and cost <= 106 else None
        if any(not row for row in current.values()):
            return None
        if exclusive + sum(min(r.exclusive for r in row) for row in current.values()) > cover:
            return None
        if cost + sum(min(r.cost for r in row) for row in current.values()) > 106:
            return None
        i = min(current, key=lambda v: len(current[v]))
        for a in current[i]:
            peers = {j: tuple(b for b in row if compatible(i, a, j, b))
                     for j, row in current.items() if j != i}
            result = search(peers, chosen+((i, a),), exclusive+a.exclusive, cost+a.cost,
                            min(cover, a.cover+a.exclusive))
            if result is not None:
                return result
        return None

    return search(dict(zip(X, choices)), (), 0, 0, exclusive_cap)


def census(scope):
    counts = Counter()
    for shape, graph in graphs():
        counts['shapes'] += 1
        h = tuple(graph[i].bit_count() for i in OTHER)
        typed = []
        for c in product(*(labels(d) for d in h)):
            lower = tuple(11+i for i, ci in enumerate(c) if ci == 8)
            if len(lower) != scope or lower and not graph[lower[0]] & X_MASK:
                continue
            counts['labels'] += 1
            old_cost = sum((8-c[i])*(graph[11+i] & X_MASK).bit_count() for i in range(3))
            if old_cost > 18 or any(c[i] < 4 and (graph[11+i] & X_MASK) for i in range(3)):
                continue
            typed.append(c)
        if not typed:
            continue
        counts['typed graphs'] += 1
        by_size = {size: tuple(cuts(graph, size)) for size in (6, 7, 8)}
        for c in typed:
            counts['analytic labels'] += 1
            choices = domains(by_size, h, c)
            if not all(choices):
                continue
            counts['individual'] += 1
            if sum(min(row.cost for row in seq) for seq in choices) > 106:
                continue
            counts['retained'] += 1
            exclusive_cap = (265-88-sum(c))//4
            model = joint(choices, low_good(h, c), exclusive_cap)
            if model is not None:
                counts['joint'] += 1
                yield shape, h, c, graph, choices, model
    fields = ('shapes', 'labels', 'typed graphs', 'analytic labels', 'individual', 'retained', 'joint')
    expected = {
        0: (7243, 735873, 3712, 73479, 1205, 210, 78),
        1: (7243, 20264, 654, 6308, 129, 0, 0),
    }
    actual = tuple(counts[key] for key in fields)
    if actual != expected[scope]:
        raise ValueError(('Unexpected census', scope, dict(counts)))
    print(dict(counts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scope', choices=('count', '0', '1'))
    parser.add_argument('--output')
    args = parser.parse_args()
    if args.scope == 'count':
        print(sum(1 for _ in graphs()))
        return
    residues = list(census(int(args.scope)))
    hist = Counter(tuple(sorted(zip(h, c))) for _, h, c, _, _, _ in residues)
    expected = {((3, 7), (3, 7), (4, 6)): 78} if args.scope == '0' else {}
    if hist != expected:
        raise ValueError(('Unexpected joint labels', args.scope, dict(hist)))
    print('joint labels', dict(sorted(hist.items())))
    if args.output:
        with open(args.output, 'w', encoding='utf-8') as handle:
            json.dump(residues, handle, separators=(',', ':'))


if __name__ == '__main__':
    main()
