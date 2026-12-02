"""Necessary high-support replay for nine X, one V, one J, and an X XIII."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import argparse

X = tuple(range(9))
V, J, P, Q, R = range(9, 14)
A = 8
U = X[:5]
O = X[5:]
RIGHT = (A, 5, 6, 7, Q, R)
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
OM = sum(1 << i for i in O)
UM = sum(1 << i for i in U)
TYPES = tuple(tuple(combinations(range(6), n)) for n in range(4))


def mask(group):
    return sum(1 << i for i in group)


def bits(left):
    while left:
        bit = left & -left
        yield bit.bit_length() - 1
        left ^= bit


ROOT = mask(U + (V, J, P))


def graphs(hp):
    for first in range((hp - 1) // 2 + 1):
        demand = (2, 2, 2, 2, 2 + first, 1 + hp - first)
        for rows in combinations_with_replacement(TYPES[2], 5):
            remain = list(demand)
            for row in rows:
                for j in row:
                    remain[j] -= 1
            if min(remain) < 0:
                continue
            for p_row in TYPES[hp]:
                left = [count - (j in p_row) for j, count in enumerate(remain)]
                if min(left) < 0:
                    continue
                leaf, = (j for j, count in enumerate(left) for _ in range(count))
                adj = [0] * 14
                for i, row in zip(U + (V, P), rows + ((leaf,), p_row)):
                    for j in row:
                        neighbor = RIGHT[j]
                        adj[i] |= 1 << neighbor
                        adj[neighbor] |= 1 << i
                yield tuple(adj)
                if not adj[Q] & adj[R]:
                    adj[Q] |= 1 << R
                    adj[R] |= 1 << Q
                    yield tuple(adj)


def high_label(h):
    return max(c for c in range(8) if h + c <= 11 and (h + c != 11 or c == 6))


def templates(hp, hq, hr):
    c = (8,) * 11 + (7, high_label(hq), high_label(hr))
    h = (2,) * 9 + (1, 0, hp, hq, hr)
    grades = tuple(a + b for a, b in zip(c, h))
    pure = (1 << P) - 1
    for i in (P, Q, R):
        if (grades[i], c[i]) in ((10, 7), (11, 6)):
            pure |= 1 << i
    for n, t, target, cap in ((12, 6, 60, 4), (13, 8, 75, 1)):
        for selected in combinations(range(14), t):
            s = mask(selected)
            delta = sum(8 - c[i] for i in selected)
            g = sum(grades[i] for i in selected)
            if g < target:
                continue
            # Only the already derived one-J profiles can be actual.
            if n == 13:
                if delta != 1 or not (s & (1 << V) and s & (1 << J)):
                    continue
            elif delta > 2 or s & (1 << J):
                continue
            elif delta + 2 + int(not s & (1 << V)) > cap:
                continue
            x = (s & XM).bit_count()
            floor = 2 * (n - 11) + delta
            cover = (27 + 2 * x) if n == 12 else (20 + x)
            yield s, selected, g - target, cap - delta, n - 10, floor, cover, pure


@cache
def rows(hp, hq, hr):
    return tuple(templates(hp, hq, hr))


def compatible(i, a, j, b):
    shared = (a[0] & b[0] & a[5] & b[5]).bit_count()
    return ((not a[0] & 1 << j or shared <= a[1] + b[2]) and
            (not b[0] & 1 << i or shared <= b[1] + a[2]))


def options(adj, hp):
    hq, hr = adj[Q].bit_count(), adj[R].bit_count()
    result = [[] for _ in X]
    for s, selected, raw, cap, moves, f, cover, pure in rows(hp, hq, hr):
        if any(adj[v] & s for v in selected):
            continue
        possible = XM & ~s
        if s != ROOT or moves != 3:
            possible &= ~(1 << A)
        if moves != 2 or f not in (3, 4) or (s & OM).bit_count() < 3:
            possible &= ~UM
        if f == 3 and (s & OM).bit_count() != 3:
            possible &= ~UM
        available = tuple(i for i in bits(possible) if adj[i] & ~s == 0)
        if not available:
            continue
        cross = tuple((adj[i] & s).bit_count() for i in bits(ALL ^ s))
        sigma = sum(max(0, 2 - d) for d in cross)
        excess = sum(max(0, d - 2) for d in cross)
        slack = min(raw - excess, cap - sigma)
        if slack < 0:
            continue
        row = s, slack, moves, f, cover, pure
        for i in available:
            result[i].append(row)
    return result


def some_compatible(domains):
    if not all(domains):
        return None

    def visit(left, seen, floor, ceiling):
        if floor + sum(min(row[3] for row in rs) for rs in left.values()) > ceiling:
            return None
        if not left:
            return seen
        i = min(left, key=lambda k: len(left[k]))
        for row in left[i]:
            after = {j: [other for other in rs if compatible(i, row, j, other)]
                     for j, rs in left.items() if j != i}
            if all(after.values()):
                win = visit(after, seen + ((i, row),), floor + row[3],
                            min(ceiling, row[4] + row[3]))
                if win is not None:
                    return win
        return None

    return visit(dict(enumerate(domains)), (), 0, 30)


EXPECTED = {1: (2560, 0, 0), 2: (4354, 0, 0), 3: (7150, 60, 0)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('p_degrees', nargs='*', type=int)
    args = p.parse_args()
    for hp in args.p_degrees or EXPECTED:
        if hp not in EXPECTED:
            p.error('positive high degree must be 1, 2 or 3')
        counts = Counter()
        for adj in graphs(hp):
            counts['graphs'] += 1
            opts = options(adj, hp)
            counts['local'] += all(opts)
            solution = some_compatible(opts)
            if solution is not None:
                counts['joint'] += 1
                if counts['joint'] <= 15:
                    print('SURVIVOR', hp, adj, sorted(solution), flush=True)
        result = tuple(counts[k] for k in ('graphs', 'local', 'joint'))
        assert result == EXPECTED[hp], (hp, result)
        print(hp, result, flush=True)


if __name__ == '__main__':
    main()
