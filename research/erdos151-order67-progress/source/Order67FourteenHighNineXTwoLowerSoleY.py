"""Rooted high-only replay for nine X, sole Y, two lower eights."""
from collections import Counter
from functools import cache
from itertools import combinations, product
import argparse

X = tuple(range(9))
L = (9, 10)
Y, P, Q = 11, 12, 13
XM = (1 << 9) - 1
YPURE = (1 << P) - 1
ALL = (1 << 14) - 1
PAIRS = tuple(combinations(range(6), 2))
TRIPLES = tuple(combinations(range(6), 3))

# chosen X, J flag, h at selected P (zero means omitted), right degrees,
# fixed extra edge between the first omitted X and P, optional P–Q edge,
# root low excess allowance.
CASES = {
    'zero-vv': (6, False, 0, (4, 2, 2, 2, 2, 2), None, True, 1),
    'zero-vv-short-p': (6, False, 0, (4, 2, 2, 2, 1, 3), None, True, 0),
    'zero-vv-short-x-p': (6, False, 0, (4, 1, 2, 2, 2, 3), P, True, 0),
    'zero-vv-short-x-q': (6, False, 0, (4, 1, 2, 2, 2, 3), Q, True, 0),
    'zero-vj-short-p': (6, True, 0, (4, 2, 2, 2, 1, 2), None, True, 0),
    'zero-vj-short-x': (6, True, 0, (4, 1, 2, 2, 2, 2), P, True, 0),
    'one-vv-p9': (5, False, 2, (4, 2, 2, 2, 2, 2), None, False, 0),
    'one-vv-p10': (5, False, 3, (4, 2, 2, 2, 2, 3), None, False, 0),
    'one-vj-p10': (5, True, 3, (4, 2, 2, 2, 2, 2), None, False, 0),
}


def mask(vals):
    return sum(1 << v for v in vals)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def coordinate_rows(margin, count, min_index=0):
    if count == 0:
        yield (), margin
        return
    for index in range(min_index, len(PAIRS)):
        pair = PAIRS[index]
        if all(margin[k] for k in pair):
            remaining = tuple(d - (i in pair) for i, d in enumerate(margin))
            for tail, residue in coordinate_rows(remaining, count - 1, index):
                yield (pair,) + tail, residue


def projections(case):
    count, has_j, h_p, target, weak_mate, optional, _ = CASES[case]
    right = (Y,) + X[count:] + ((Q,) if h_p else (P, Q))
    live = L[:1] if has_j else L
    left = X[:count] + live + ((P,) if h_p else ())
    pivot_choices = {0: ((),), 2: PAIRS, 3: TRIPLES}[h_p]
    for x_rows, remain in coordinate_rows(target, count):
        for pivot in pivot_choices:
            residue = tuple(d - (i in pivot) for i, d in enumerate(remain))
            if min(residue) < 0:
                continue
            leaves = tuple((i,) for i, d in enumerate(residue) for _ in range(d))
            assert len(leaves) == len(live)
            rows = x_rows + leaves + ((pivot,) if h_p else ())
            graph = [0] * 14
            for v, row in zip(left, rows):
                for k in row:
                    w = right[k]
                    graph[v] |= 1 << w
                    graph[w] |= 1 << v
            if weak_mate is not None:
                w = X[count]
                if graph[weak_mate] & graph[w]:
                    continue
                graph[weak_mate] |= 1 << w
                graph[w] |= 1 << weak_mate
            yield tuple(graph)
            if optional and not graph[P] & graph[Q]:
                graph[P] |= 1 << Q
                graph[Q] |= 1 << P
                yield tuple(graph)


def generic_domain(degree):
    # The only possible grade-eleven generic is C=(11,6); Y is unique.
    return tuple(c for c in range(8) if 6 <= c + degree <= 11
                 and (c + degree != 11 or c == 6))


@cache
def support_rows(has_j, hp, hq, cp, cq):
    grade = (10,) * 9 + (9, 9 - has_j, 11, hp + cp, hq + cq)
    deficit = (0,) * 11 + (1, 8 - cp, 8 - cq)
    pure = YPURE
    for i, h, c in ((P, hp, cp), (Q, hq, cq)):
        if (h, c) in ((3, 7), (5, 6)):
            pure |= 1 << i
    full = []
    for moves, t, target, cap in ((2, 6, 60, 4), (3, 8, 75, 1)):
        for support in combinations(range(14), t):
            delta = sum(deficit[i] for i in support)
            unavoidable = sum(1 + (has_j and i == L[1]) for i in L if i not in support)
            h_grade = sum(grade[i] for i in support)
            if h_grade < target or delta + unavoidable > cap:
                continue
            s = mask(support)
            k = (s & (XM | 1 << Y)).bit_count()
            cover = (27 + 2 * k) if moves == 2 else (20 + k)
            exclusive = 2 * (moves - 1) + delta
            full.append((s, support, h_grade - target, cap - delta, moves,
                         exclusive, cover, pure))
    return tuple(full)


def compatible(i, a, j, b):
    common = (a[0] & b[0] & a[5] & b[5]).bit_count()
    return ((not a[0] & 1 << j or common <= a[1] + b[2]) and
            (not b[0] & 1 << i or common <= b[1] + a[2]))


def cut_metrics(graph, support, chosen):
    if any(graph[i] & support for i in chosen):
        return None
    omitted = ALL ^ support
    marks = tuple(i for i in members(omitted & XM) if not graph[i] & ~support)
    if not marks:
        return None
    crossing = tuple((graph[i] & support).bit_count() for i in members(omitted))
    excess = sum(max(d - 2, 0) for d in crossing)
    shortage = sum(max(2 - d, 0) for d in crossing)
    return marks, excess, shortage


def options(case, graph, metrics, hp, hq, cp, cq):
    count, has_j, h_p, _, _, _, low_slack = CASES[case]
    s0 = mask(X[:count] + L + ((P,) if h_p else ()))
    pure0 = YPURE | ((1 << P) if (hp, cp) == (3, 7) else 0)
    root = s0, low_slack, 2, 4 + bool(h_p), 20 + count, pure0
    domains = [[] for _ in X]
    for s, support, raw, cap, moves, f, cover, pure in support_rows(has_j, hp, hq, cp, cq):
        if s not in metrics:
            metrics[s] = cut_metrics(graph, s, support)
        values = metrics[s]
        if values is None:
            continue
        marks, excess, shortage = values
        low = min(raw - excess, cap - shortage)
        if low < 0:
            continue
        row = (s, low, moves, f, cover, pure)
        for i in marks:
            if compatible(i, row, Y, root):
                domains[i].append(row)
    return root, domains


def simultaneous(root, domains):
    if not all(domains):
        return None

    def go(left, picks, cost, limit):
        if cost + sum(min(r[3] for r in options) for options in left.values()) > limit:
            return None
        if not left:
            return picks
        i = min(left, key=lambda j: len(left[j]))
        for r in left[i]:
            preserved = {j: [s for s in options if compatible(i, r, j, s)]
                         for j, options in left.items() if j != i}
            bound = min(limit, r[4] + r[3] - root[3])
            if all(preserved.values()):
                result = go(preserved, picks + [(i, r)], cost + r[3], bound)
                if result is not None:
                    return result
        return None

    return go({i: options for i, options in enumerate(domains)}, [], 0, root[4])


EXPECTED = {
    'zero-vv': (1763, 35030, 345, 0),
    'zero-vv-short-p': (1270, 21900, 665, 0),
    'zero-vv-short-x-p': (984, 24600, 118, 0),
    'zero-vv-short-x-q': (929, 22170, 0, 0),
    'zero-vj-short-p': (458, 7184, 84, 0),
    'zero-vj-short-x': (362, 7995, 0, 0),
    'one-vv-p9': (5170, 20680, 6136, 0),
    'one-vv-p10': (6520, 32600, 6904, 0),
    'one-vj-p10': (2260, 9040, 384, 0),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', metavar='CASE', nargs='*')
    args = parser.parse_args()
    for case in args.cases or CASES:
        if case not in CASES:
            parser.error(f'unknown scope {case}')
        stats = Counter()
        for graph in projections(case):
            stats['cuts'] += 1
            hp, hq = graph[P].bit_count(), graph[Q].bit_count()
            metrics = {}
            fixed_p = (7,) if CASES[case][2] else generic_domain(hp)
            for cp, cq in product(fixed_p, generic_domain(hq)):
                stats['labels'] += 1
                root, domains = options(case, graph, metrics, hp, hq, cp, cq)
                if all(domains):
                    stats['local'] += 1
                joint = simultaneous(root, domains)
                if joint is not None:
                    stats['joint'] += 1
                    if stats['joint'] <= 12:
                        print('SURVIVOR', case, graph, (cp, cq), sorted(joint), flush=True)
        result = tuple(stats[k] for k in ('cuts', 'labels', 'local', 'joint'))
        assert result == EXPECTED[case], (case, result)
        print(case, result, flush=True)


if __name__ == '__main__':
    main()
