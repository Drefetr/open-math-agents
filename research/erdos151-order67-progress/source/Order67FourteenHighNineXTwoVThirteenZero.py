"""Rooted high-support replay for nine X, two V, and a deficit-zero XIII."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
import argparse

X = tuple(range(9))
V, W, P, Q, R = range(9, 14)
A = 8
U = X[:6]
RIGHT = (A, 6, 7, P, Q, R)
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
UM = sum(1 << i for i in U)
PAIRS = tuple(combinations(range(6), 2))
DEMANDS = {'224': (2, 2, 4), '233': (2, 3, 3)}


def mask(group):
    return sum(1 << i for i in group)


def bits(left):
    while left:
        bit = left & -left
        yield bit.bit_length() - 1
        left ^= bit


ROOT = mask(U + (V, W))


def graphs(columns):
    demand = (2, 2, 2) + columns
    for rows in combinations_with_replacement(PAIRS, 6):
        remain = list(demand)
        for row in rows:
            for j in row:
                remain[j] -= 1
        if min(remain) < 0:
            continue
        leaves = tuple((j,) for j, count in enumerate(remain) for _ in range(count))
        assert len(leaves) == 2
        adj = [0] * 14
        for i, row in zip(U + (V, W), rows + leaves):
            for j in row:
                neighbor = RIGHT[j]
                adj[i] |= 1 << neighbor
                adj[neighbor] |= 1 << i
        yield from completions(adj, tuple(combinations((P, Q, R), 2)))


def completions(adj, edges, start=0):
    if start == len(edges):
        yield tuple(adj)
        return
    yield from completions(adj, edges, start + 1)
    i, j = edges[start]
    if not adj[i] & adj[j]:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
        yield from completions(adj, edges, start + 1)
        adj[i] ^= 1 << j
        adj[j] ^= 1 << i


def high_label(h):
    return max(c for c in range(8) if h + c <= 11 and (h + c != 11 or c == 6))


def templates(hp, hq, hr):
    c = (8,) * 11 + (high_label(hp), high_label(hq), high_label(hr))
    h = (2,) * 9 + (1, 1, hp, hq, hr)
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
            if n == 13:
                if delta > 1 or not (s & (1 << V) and s & (1 << W)):
                    continue
            elif delta > 3 or delta + (not s & 1 << V) + (not s & 1 << W) > cap:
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


def options(adj):
    hp, hq, hr = (adj[i].bit_count() for i in (P, Q, R))
    result = [[] for _ in X]
    for s, selected, raw, cap, moves, f, cover, pure in rows(hp, hq, hr):
        if any(adj[v] & s for v in selected):
            continue
        possible = XM & ~s
        if s != ROOT or moves != 3:
            possible &= ~(1 << A)
        if moves != 2:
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


EXPECTED = {'224': (3470, 0, 0), '233': (4742, 0, 0)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('columns', nargs='*')
    args = p.parse_args()
    for name in args.columns or DEMANDS:
        if name not in DEMANDS:
            p.error('generic column widths must be 224 or 233')
        counts = Counter()
        for adj in graphs(DEMANDS[name]):
            counts['graphs'] += 1
            opts = options(adj)
            counts['local'] += all(opts)
            solution = some_compatible(opts)
            if solution is not None:
                counts['joint'] += 1
                if counts['joint'] <= 40:
                    print('SURVIVOR', name, adj, sorted(solution), flush=True)
        result = tuple(counts[k] for k in ('graphs', 'local', 'joint'))
        assert result == EXPECTED[name], (name, result)
        print(name, result, flush=True)


if __name__ == '__main__':
    main()
