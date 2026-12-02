"""The balanced high cut with nine X, a sole Y and one lower V."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product

X = tuple(range(9))
L, Y, P, Q, R = range(9, 14)
RIGHT = (Y,) + X[6:] + (Q, R)
XM = (1 << 9) - 1
KNOWN_LOW_BARE = (1 << P) - 1
ALL = (1 << 14) - 1
PAIR_ROWS = tuple(combinations(range(6), 2))
CASES = {'p8': 1, 'p9': 2, 'p10': 3}


def mask(items):
    return sum(1 << i for i in items)


def bits(left):
    while left:
        bit = left & -left
        yield bit.bit_length() - 1
        left ^= bit


CORE = mask(X[:6])
ROOT = CORE | (1 << L) | (1 << P)


def sorted_x_rows(margin, count, first=0):
    if count == 0:
        yield (), margin
        return
    pairs = PAIR_ROWS
    for k in range(first, len(pairs)):
        pair = pairs[k]
        if not all(margin[i] for i in pair):
            continue
        remaining = tuple(d - (i in pair) for i, d in enumerate(margin))
        for tail, leftover in sorted_x_rows(remaining, count - 1, k):
            yield (pair,) + tail, leftover


def add_edge(graph, i, j):
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def cuts(hp):
    positive_mates = {1: (), 2: (R,), 3: (Q, R)}[hp]
    for rows, leftover in sorted_x_rows((2,) * 6, 6):
        assert not any(leftover)
        graph = [0] * 14
        for i, columns in zip(X[:6], rows):
            for j in columns:
                add_edge(graph, i, RIGHT[j])
        add_edge(graph, Y, L)
        add_edge(graph, Y, P)
        for j in positive_mates:
            add_edge(graph, P, j)
        yield tuple(graph)
        if not graph[Q] & graph[R]:
            add_edge(graph, Q, R)
            yield tuple(graph)


def c_domain(h):
    return tuple(c for c in range(8) if 6 <= h + c <= 10)


@cache
def candidate_rows(hp, hq, hr, cq, cr):
    grades = (10,) * 9 + (9, 11, 7 + hp, hq + cq, hr + cr)
    deficit = (0,) * 10 + (1, 1, 8 - cq, 8 - cr)
    pure = KNOWN_LOW_BARE
    for i, h, c in ((P, hp, 7), (Q, hq, cq), (R, hr, cr)):
        if (h, c) == (3, 7):
            pure |= 1 << i
    rows = []
    for support in combinations([i for i in range(14) if i != L], 6):
        s = mask(support)
        delta = sum(deficit[i] for i in support)
        grade = sum(grades[i] for i in support)
        if grade < 60 or (s != CORE and delta not in (1, 2)):
            continue
        k = (s & (XM | 1 << Y)).bit_count()
        rows.append((s, support, grade - 60, 4 - delta, 2 + delta, 27 + 2 * k, pure))
    return tuple(rows)


def compatible(i, a, j, b):
    shared = (a[0] & b[0] & a[5] & b[5]).bit_count()
    return ((not a[0] & 1 << j or shared <= a[1] + b[2]) and
            (not b[0] & 1 << i or shared <= b[1] + a[2]))


def cut_metrics(graph, s, chosen):
    if any(graph[i] & s for i in chosen):
        return None
    outside = ALL ^ s
    marks = tuple(i for i in bits(outside & XM) if not graph[i] & ~s)
    if not marks:
        return None
    crossings = tuple((graph[i] & s).bit_count() for i in bits(outside))
    return marks, sum(max(0, d - 2) for d in crossings), sum(max(0, 2 - d) for d in crossings)


def options(graph, metrics, hp, hq, hr, cq, cr):
    root = ROOT, 0, 2, 5, 26, KNOWN_LOW_BARE | ((1 << P) if hp == 3 else 0)
    domains = [[] for _ in X]
    for s, chosen, raw, cap, f, cover, pure in candidate_rows(hp, hq, hr, cq, cr):
        if s not in metrics:
            metrics[s] = cut_metrics(graph, s, chosen)
        values = metrics[s]
        if values is None:
            continue
        marks, excess, shortage = values
        low_slack = min(raw - excess, cap - shortage)
        if low_slack < 0:
            continue
        row = (s, low_slack, 2, f, cover, pure)
        for i in marks:
            if (i >= 6) != (s == CORE):
                continue
            if compatible(i, row, Y, root):
                domains[i].append(row)
    return root, domains


def compatible_tuples(root, domains):
    if not all(domains):
        return

    def branch(left, chosen, mass, bound):
        if mass + sum(min(r[3] for r in opts) for opts in left.values()) > bound:
            return
        if not left:
            if mass == root[4]:
                yield tuple(sorted(chosen))
            return
        i = min(left, key=lambda j: len(left[j]))
        for row in left[i]:
            sub = {j: [other for other in opts if compatible(i, row, j, other)]
                   for j, opts in left.items() if j != i}
            limit = min(bound, row[4] + row[3] - root[3])
            if all(sub.values()):
                yield from branch(sub, chosen + [(i, row)], mass + row[3], limit)

    yield from branch(dict(enumerate(domains)), [], 0, root[4])


def overloaded_low_budget(graph, hp, cq, cr, root, assignment):
    """Minimum exclusive pools exhaust the Y cover, so each root reaches its minimum."""
    if sum(row[3] for _, row in assignment) != root[4]:
        return None
    hq, hr = graph[Q].bit_count(), graph[R].bit_count()
    grades = (10,) * 9 + (9, 11, 7 + hp, hq + cq, hr + cr)
    low_spokes = (8,) * 10 + (7, 7, cq, cr)
    needs = [[] for _ in graph]
    for i, row in assignment:
        support, _, moves, f, _, _ = row
        if moves != 2:
            continue
        crossings = tuple((near & support).bit_count() for near in graph)
        omitted = tuple(j for j in bits(ALL ^ support) if j != i)
        excess = sum(max(0, crossings[j] - 2) for j in omitted)
        if sum(grades[j] for j in bits(support)) != 60 + excess:
            continue
        shortages = tuple((j, 2 - crossings[j]) for j in omitted if crossings[j] < 2)
        # Each nonexclusive retained low needs at least one of these free incidences.
        # In equality, every shortage must be filled by a distinct retained low.
        if sum(d for _, d in shortages) != 6 - f:
            continue
        excludes = support | mask(j for j in omitted if crossings[j] >= 2)
        for target, n in shortages:
            needs[target].append((i, n, excludes))
    for target, holders in enumerate(needs):
        for size in range(1, len(holders) + 1):
            for group in combinations(holders, size):
                total = sum(n for _, n, _ in group)
                if total <= low_spokes[target]:
                    continue
                if all(excludes & (1 << j) or other & (1 << i)
                       for (i, _, excludes), (j, _, other) in combinations(group, 2)):
                    return target, total, low_spokes[target]
    return None



EXPECTED = {
    'p8': (214, 4180, 12, 0, 0, 0, 0, ()),
    'p9': (214, 4700, 9, 3, 3, 3, 0, (((9, 9, 8), 3),)),
    'p10': (130, 3250, 15, 9, 9, 9, 0, (((9, 10, 8), 9),)),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='*', metavar='CASE')
    args = parser.parse_args()
    for case in args.cases or CASES:
        if case not in CASES:
            parser.error(f'unknown case {case}')
        hp = CASES[case]
        count = Counter()
        witnesses = Counter()
        for graph in cuts(hp):
            count['graphs'] += 1
            hq, hr = graph[Q].bit_count(), graph[R].bit_count()
            metrics = {}
            for cq, cr in product(c_domain(hq), c_domain(hr)):
                count['labels'] += 1
                root, domains = options(graph, metrics, hp, hq, hr, cq, cr)
                if all(domains):
                    count['local'] += 1
                joint = False
                for assignment in compatible_tuples(root, domains):
                    joint = True
                    count['tuples'] += 1
                    overload = overloaded_low_budget(
                        graph, hp, cq, cr, root, assignment)
                    if overload is not None:
                        count['budget'] += 1
                        witnesses[overload] += 1
                    else:
                        count['leftover'] += 1
                        if count['leftover'] <= 12:
                            print('SURVIVOR', case, graph, (cq, cr), assignment, flush=True)
                count['joint'] += joint
        result = (*tuple(count[k] for k in
                         ('graphs', 'labels', 'local', 'joint', 'tuples', 'budget', 'leftover')),
                  tuple(sorted(witnesses.items())))
        assert result == EXPECTED[case], (case, result)
        print(case, result, flush=True)


if __name__ == '__main__':
    main()
