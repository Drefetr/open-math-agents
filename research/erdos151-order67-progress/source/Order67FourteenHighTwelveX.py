"""Enumerate the necessary bare high projections with exactly twelve X."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from typing import NamedTuple


X = tuple(range(12))
P, Q = 12, 13
X_MASK = (1 << P) - 1
ALL = (1 << 14) - 1
KINDS = ('cycle', 'pp', 'pq', 'qq')
MINIMUM = (4, 3, 1, 3)


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def component_lists(total, least=(1, 0)):
    if total == 0:
        yield ()
    for size in range(least[0], total + 1):
        for kind, minimum in enumerate(MINIMUM):
            component = (size, kind)
            if size >= minimum and component >= least:
                for rest in component_lists(total - size, component):
                    yield (component,) + rest


def high_graphs():
    for components in component_lists(len(X)):
        swapped = tuple(sorted((size, 4 - kind if kind in (1, 3) else kind)
                               for size, kind in components))
        if components > swapped:
            continue
        for pq in range(1 if (1, 2) in components else 2):
            graph = [0] * 14

            def edge(a, b):
                graph[a] |= 1 << b
                graph[b] |= 1 << a

            if pq:
                edge(P, Q)
            start = 0
            for size, kind in components:
                last = start + size - 1
                for v in range(start, last):
                    edge(v, v + 1)
                if kind == 0:
                    edge(start, last)
                else:
                    edge(start, Q if kind == 3 else P)
                    edge(last, P if kind == 1 else Q)
                start = last + 1
            assert all(graph[v].bit_count() == 2 for v in X)
            assert all(not graph[v] & graph[w]
                       for v in range(14) for w in members(graph[v]))
            yield (components, pq), tuple(graph)


def labels(h, allow_y):
    return tuple(c for c in range(9) if 6 <= h + c <= 11 and h + 2*c <= 18
                 and (h, c) != (2, 8)
                 and (h + c < 11 or c >= 6)
                 and (allow_y or (h, c) != (4, 7)))


class Cut(NamedTuple):
    support: int
    marks: tuple
    excess: int
    shortage: int
    generic_shortage: int


def cuts(graph, size):
    for vertices in combinations(range(14), size):
        support = mask(vertices)
        if any(graph[v] & support for v in vertices):
            continue
        crossings = tuple((v, (graph[v] & support).bit_count())
                          for v in members(ALL ^ support))
        marks = tuple(v for v, degree in crossings if v < P and degree == 2)
        if marks:
            yield Cut(support, marks,
                      sum(max(0, degree - 2) for _, degree in crossings),
                      sum(max(0, 2 - degree) for _, degree in crossings),
                      sum(max(0, 2 - degree) for v, degree in crossings if v >= P))


class Option(NamedTuple):
    support: int
    low: int
    swaps: int
    exclusive: int
    cover: int
    retention_cost: int


def domains(twelves, thirteens, h, c):
    rows = [[] for _ in X]
    for cut in twelves:
        selected = tuple(i for i in range(2) if cut.support & (1 << (P+i)))
        grade = 60 + sum(h[i] + c[i] - 10 for i in selected)
        delta = sum(8 - c[i] for i in selected)
        low = min(grade - 60 - cut.excess, 4 - delta - cut.shortage)
        if low >= 0:
            count_x = (cut.support & X_MASK).bit_count()
            option = Option(cut.support, low, 2, 2 + delta, 27 + 2*count_x,
                            delta + cut.generic_shortage)
            for v in cut.marks:
                rows[v].append(option)
    if h == (3, 3) and c == (7, 7):
        for cut in thirteens:
            if cut.support & ~X_MASK or cut.excess or cut.shortage:
                continue
            option = Option(cut.support, 0, 3, 5, 32, 2)
            for v in cut.marks:
                rows[v].append(option)
    return tuple(tuple(row) for row in rows)


def low_good(h, c):
    labels = tuple((d + v, v) for d, v in zip(h, c))
    types = {(8, 8), (9, 8), (11, 6)}
    if (11, 6) not in labels:
        types.add((10, 7))
    return X_MASK | mask(P+i for i, label in enumerate(labels) if label in types)


def find_joint(choices, pure, incidence_bound):
    @cache
    def compatible(i, a, j, b):
        common = (a.support & b.support & pure).bit_count()
        return ((not a.support & (1 << j) or common <= a.low + b.swaps) and
                (not b.support & (1 << i) or common <= b.low + a.swaps))

    def search(current, chosen, exclusive, retention, cover):
        if not current:
            return chosen if exclusive <= cover and retention <= 10 else None
        if any(not domain for domain in current.values()):
            return None
        if exclusive + sum(min(row.exclusive for row in domain)
                           for domain in current.values()) > cover:
            return None
        if retention + sum(min(row.retention_cost for row in domain)
                           for domain in current.values()) > 10:
            return None
        i = min(current, key=lambda v: len(current[v]))
        for row in current[i]:
            peer = {j: tuple(option for option in domain if compatible(i, row, j, option))
                    for j, domain in current.items() if j != i}
            result = search(peer, chosen + ((i, row),), exclusive + row.exclusive,
                            retention + row.retention_cost,
                            min(cover, row.cover + row.exclusive))
            if result is not None:
                return result
        return None

    return search(dict(zip(X, choices)), (), 0, 0, incidence_bound)


def census():
    counts = Counter()
    survivors = []
    for shape, graph in high_graphs():
        counts['shapes'] += 1
        h = graph[P].bit_count(), graph[Q].bit_count()
        pairs = tuple(product(*(labels(d, True) for d in h)))
        counts['initial labels'] += len(pairs)
        counts['initial labeled shapes'] += bool(pairs)
        pairs = tuple(c for c in pairs if all(v in labels(d, False) for d, v in zip(h, c)))
        counts['no Y labels'] += len(pairs)
        pairs = tuple(c for c in pairs if max(h) <= 5 and
                      sum((d, v) == (5, 6) for d, v in zip(h, c)) <= 1)
        counts['analytic labels'] += len(pairs)
        if not pairs:
            continue
        twelves = tuple(cuts(graph, 6))
        thirteens = tuple(cuts(graph, 7)) if shape[1] and h == (3, 3) else ()
        for c in pairs:
            choices = domains(twelves, thirteens, h, c)
            if not all(choices):
                continue
            counts['local labels'] += 1
            minimum = sum(min(row.exclusive for row in domain) for domain in choices)
            if 96 + sum(c) + 4*minimum > 265:
                continue
            counts['weighted labels'] += 1
            choices = tuple(tuple(row for row in domain
                                  if minimum - min(p.exclusive for p in domain) <= row.cover)
                            for domain in choices)
            if not all(choices):
                continue
            counts['cover labels'] += 1
            if sum(min(row.retention_cost for row in domain) for domain in choices) > 10:
                continue
            counts['retention labels'] += 1
            joint = find_joint(choices, low_good(h, c), (265-96-sum(c)) // 4)
            if joint is not None:
                counts['joint labels'] += 1
                survivors.append((shape, h, c, choices, joint))
    return counts, survivors


def main():
    counts, survivors = census()
    expected = {
        'shapes': 615, 'initial labeled shapes': 612, 'initial labels': 14805,
        'no Y labels': 13650, 'analytic labels': 10217, 'local labels': 325,
        'weighted labels': 277, 'cover labels': 277, 'retention labels': 61,
        'joint labels': 54,
    }
    surviving_labels = Counter((h, c) for _, h, c, _, _ in survivors)
    if counts != expected or surviving_labels != {((3, 3), (7, 7)): 54}:
        raise ValueError(('Unexpected high census', dict(counts), dict(surviving_labels)))
    print(dict(counts))
    print('joint labels:', dict(surviving_labels))


if __name__ == '__main__':
    main()
