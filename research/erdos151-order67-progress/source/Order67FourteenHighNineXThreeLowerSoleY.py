"""Exact rooted high projections for nine X, one Y and three lower eights."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import argparse

X = tuple(range(9))
LOW = (9, 10, 11)
Y, Q = 12, 13
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
PAIRS = tuple(combinations(range(6), 2))
TRIPLES = tuple(combinations(range(6), 3))


def mask(vertices):
    return sum(1 << v for v in vertices)


def bits(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value ^= bit


# Columns always start with Y and then the omitted X in their natural order.
# An omitted lower eight in a column list has its sole old mate in the root.
CASES = {
    'delta1': (4, LOW, True, (), (4, 2, 2, 2, 2, 2), False),
    'five-short-q': (5, LOW, False, (Q,), (4, 2, 2, 2, 2, 1), False),
    'five-short-x': (5, LOW, False, (Q,), (4, 1, 2, 2, 2, 2), True),
    'six-vv': (6, LOW[:2], False, (LOW[2], Q), (4, 2, 2, 2, 1, 3), False),
    'six-vj': (6, (LOW[0], LOW[2]), False, (LOW[1], Q), (4, 2, 2, 2, 1, 2), False),
}


def unordered_pairs(capacity, count, first=0):
    if not count:
        yield capacity, ()
        return
    for k in range(first, len(PAIRS)):
        a, b = PAIRS[k]
        if capacity[a] and capacity[b]:
            left = tuple(c - (i == a or i == b) for i, c in enumerate(capacity))
            for residual, tail in unordered_pairs(left, count - 1, k):
                yield residual, ((a, b),) + tail


def cut_graphs(case):
    count, lowers, select_q, last_columns, target, add_edge = CASES[case]
    right = (Y,) + X[count:] + last_columns
    live_leaves = lowers if case != 'six-vj' else lowers[:1]
    left = X[:count] + live_leaves + ((Q,) if select_q else ())
    for remaining, x_rows in unordered_pairs(target, count):
        for q_cols in TRIPLES if select_q else ((),):
            residual = tuple(c - (i in q_cols) for i, c in enumerate(remaining))
            if min(residual) < 0:
                continue
            leaves = tuple((i,) for i, c in enumerate(residual) for _ in range(c))
            assert len(leaves) == len(live_leaves)
            rows = x_rows + leaves + ((q_cols,) if select_q else ())
            adjacency = [0] * 14
            for v, cols in zip(left, rows):
                for col in cols:
                    w = right[col]
                    adjacency[v] |= 1 << w
                    adjacency[w] |= 1 << v
            if add_edge:
                weak = X[count]
                if adjacency[weak] & adjacency[Q]:
                    continue
                adjacency[weak] |= 1 << Q
                adjacency[Q] |= 1 << weak
            yield tuple(adjacency)


def rows(case, q_degree, q_low):
    j = int(case == 'six-vj')
    grades = (10,) * 9 + (9, 9, 9 - j, 11, q_degree + q_low)
    deficits = (0,) * 12 + (1, 8 - q_low)
    # All X,V,J,Y are low-bare. For the only possible Q with grade ten, Q is A.
    pure = (1 << Q) - 1
    if (q_degree, q_low) == (3, 7):
        pure |= 1 << Q
    for n, t, target, cap in ((12, 6, 60, 4), (13, 8, 75, 1)):
        for chosen in combinations(range(14), t):
            chosen_mask = mask(chosen)
            grade = sum(grades[i] for i in chosen)
            delta = sum(deficits[i] for i in chosen)
            unavoidable = sum(1 + (j and i == LOW[-1]) for i in LOW if i not in chosen)
            if grade < target or delta + unavoidable > cap:
                continue
            k = (chosen_mask & (XM | 1 << Y)).bit_count()
            cover = (27 + 2 * k) if n == 12 else (20 + k)
            yield chosen_mask, chosen, target, grade, cap - delta, n - 10, 2 * (n - 11) + delta, cover, pure


@lru_cache(maxsize=None)
def templates(case, q_degree, q_low):
    return tuple(rows(case, q_degree, q_low))


def compatible(i, a, j, b):
    shared = (a[0] & b[0] & a[5] & b[5]).bit_count()
    return ((not a[0] & 1 << j or shared <= a[1] + b[2]) and
            (not b[0] & 1 << i or shared <= b[1] + a[2]))


def options(case, graph, q_degree, q_low):
    selected_x, selected_lowers, with_q, _, _, _ = CASES[case]
    root_support = mask(X[:selected_x] + selected_lowers + ((Q,) if with_q else ()))
    pure = ((1 << Q) - 1) | ((1 << Q) if (q_degree, q_low) == (3, 7) else 0)
    root = root_support, 0, 2, 4 + with_q, 20 + selected_x, pure
    options = [[] for _ in X]
    for support, chosen, target, grade, cap, steps, f, cover, pure in templates(case, q_degree, q_low):
        if any(graph[v] & support for v in chosen):
            continue
        exterior = ALL ^ support
        marks = tuple(i for i in bits(exterior & XM) if graph[i] & ~support == 0)
        if not marks:
            continue
        excess = shortage = 0
        for v in bits(exterior):
            d = (graph[v] & support).bit_count()
            excess += max(d - 2, 0)
            shortage += max(2 - d, 0)
        low_slack = min(grade - target - excess, cap - shortage)
        if low_slack < 0:
            continue
        row = support, low_slack, steps, f, cover, pure
        for i in marks:
            if compatible(i, row, Y, root):
                options[i].append(row)
    return root, options


def feasible(root, opts):
    if not all(opts):
        return False

    def recurse(left, spent, total_limit):
        if spent + sum(min(r[3] for r in rows) for rows in left.values()) > total_limit:
            return False
        if not left:
            return True
        i = min(left, key=lambda k: len(left[k]))
        for row in left[i]:
            next_left = {j: [r for r in rows if compatible(i, row, j, r)]
                         for j, rows in left.items() if j != i}
            bound = min(total_limit, row[4] + row[3] - root[3])
            if all(next_left.values()) and recurse(next_left, spent + row[3], bound):
                return True
        return False

    return recurse({i: opts[i] for i in X}, 0, root[4])



EXPECTED = {
    'delta1': (5390, 5390, 5390, 0),
    'five-short-q': (700, 2100, 390, 0),
    'five-short-x': (605, 3025, 160, 0),
    'six-vv': (700, 3500, 700, 0),
    'six-vj': (247, 988, 0, 0),
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('cases', nargs='*', metavar='CASE', help=', '.join(CASES))
    args = p.parse_args()
    for case in args.cases or CASES:
        if case not in CASES:
            p.error(f'unknown scope {case}')
        stats = Counter()
        for graph in cut_graphs(case):
            stats['cuts'] += 1
            q_degree = graph[Q].bit_count()
            q_domain = (7,) if case == 'delta1' else range(6 - q_degree, 8)
            for q_low in q_domain:
                stats['labels'] += 1
                root, opts = options(case, graph, q_degree, q_low)
                if all(opts):
                    stats['local'] += 1
                if feasible(root, opts):
                    stats['joint'] += 1
                    if stats['joint'] < 21:
                        print('SURVIVOR', case, graph, q_low, flush=True)
        result = tuple(stats[k] for k in ('cuts', 'labels', 'local', 'joint'))
        assert result == EXPECTED[case], (case, result)
        print(case, result, flush=True)


if __name__ == '__main__':
    main()
