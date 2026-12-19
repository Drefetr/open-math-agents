"""Finite signing checks for Boards.md. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError('Enable assertions')


def fans():
    # U=1, V=2, P=3. A chord is positive iff the labels intersect.
    checks = [((a,), 5, 'minus') for a in (1, 3)]
    checks += [((a, 2), 6, 'or') for a in (1, 3)]
    checks += [((3, a), 6, 'equal') for a in (1, 3)]
    counts = Counter()
    for prefix, n, mode in checks:
        allowed = []
        for w in product((-1, 1), repeat=n):
            if mode == 'minus' and w[0] != -1:
                continue
            if mode == 'or' and (w[0], w[1]) == (1, -1):
                continue
            if mode == 'equal' and w[0] != w[1]:
                continue
            allowed.append(w)

        for suffix in combinations_with_replacement((1, 2, 3), n - len(prefix)):
            label = prefix + suffix
            possible = [(x, y) for x, y in combinations(range(n), 2)
                        if y >= len(prefix) and not label[x] == label[y] == 3]

            def visit(start, adjacency, words):
                assert words, (mode, label, adjacency)
                counts[mode] += 1
                for i in range(start, len(possible)):
                    x, y = possible[i]
                    if adjacency[x] & adjacency[y]:
                        continue
                    c = 1 if label[x] & label[y] else -1
                    kept = [w for w in words if not w[x] == w[y] == c]
                    nxt = adjacency.copy()
                    nxt[x] |= 1 << y
                    nxt[y] |= 1 << x
                    visit(i + 1, nxt, kept)
            visit(0, [0] * n, allowed)
    print('Fan tests', dict(counts))


def subsets(items):
    items = sorted(items)
    for k in range(len(items) + 1):
        for choice in combinations(items, k):
            yield set(choice)


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for x in range(max(p, default=-1) + 2):
            yield p + (x,)


def boards(m):
    # Board rows are the exterior endpoints u,v and highs.
    for n in range(2, m + 1):
        for rows in combinations_with_replacement(range(n), m):
            if rows[1] >= 2 or rows.count(0) < rows.count(1):
                continue
            if not set(range(2, n)) <= set(rows):
                continue
            for cols in partitions(m):
                board = tuple(zip(rows, cols))
                if len(set(board)) != m or tuple(sorted(board)) != board:
                    continue
                aa, hh = set(), set()
                for (x, a), (y, b) in combinations(board, 2):
                    if x == y:
                        aa.add((a, b))
                    if a == b and x >= 2:
                        hh.add((x, y))
                for J, F, types in product(subsets(aa), subsets(hh),
                                           product(range(4), repeat=n - 2)):
                    X = {(0, 1)} | F | {(t, i + 2) for i, k in enumerate(types)
                                        for t in range(2) if k & (1 << t)}
                    E = {}
                    for i, j in combinations(range(m), 2):
                        x, a = board[i]
                        y, b = board[j]
                        if x == y and (a, b) in J:
                            E[i, j] = 0
                        if a == b and (x, y) in X:
                            if y < 2:
                                E[i, j] = 0
                            elif x < 2:
                                E[i, j] = 0 if types[y - 2] == 3 else -1
                            else:
                                s, t = types[x - 2], types[y - 2]
                                E[i, j] = (1 if s & t else -1) if s and t else None
                    if len({i for edge in E for i in edge}) < m:
                        continue
                    G = X | {(x, n + a) for x, a in board} | {(n + a, n + b) for a, b in J}
                    if any(all(e in G for e in combinations(C, 2))
                           for C in combinations(range(n + 1 + max(cols)), 4)):
                        continue
                    yield board, types, E


def survives(board, E, equal=None):
    unknown = [p for p in E if E[p] is None]
    fixed = [([0] if x < 2 else [-1, 0, 1]) for x, a in board]
    for signs in product((-1, 1), repeat=len(unknown)):
        c = E | dict(zip(unknown, signs))
        if equal and c[equal[0]] != c[equal[1]]:
            continue
        if not any(any(w) and all((w[i] == w[j] == v == 0 or
                   min(w[i], w[j], v) == -1 and max(w[i], w[j], v) == 1)
                   for (i, j), v in c.items()) for w in product(*fixed)):
            return True
    return False


def verify(m):
    counts = Counter()
    for board, types, E in boards(m):
        # First test just crossings, allowing negative I spokes.
        choices = [(-1, 0) if x < 2 else (-1, 0, 1) for x, a in board]
        if any(any(w) and all(w[i] == -w[j] for i, j in E)
               for w in product(*choices)):
            counts['direct'] += 1
            continue
        if all(t == 3 for t in types):
            counts['pages'] += 1
            continue
        if not survives(board, E):
            counts['arbitrary'] += 1
            continue
        # Insert an outside high x first, requiring equal signs to
        # two nonadjacent earlier highs, at least one a common page.
        def can_tie():
            for i, (x, a) in enumerate(board):
                if x < 2 or types[x - 2]:
                    continue
                for j, k in combinations(range(m), 2):
                    y, b = board[j]
                    z, c = board[k]
                    if y < 2 or y == z or not a == b == c or (j, k) in E:
                        continue
                    s, t = types[y - 2], types[z - 2]
                    if not s or not t or 3 not in (s, t):
                        continue
                    pair = (tuple(sorted((i, j))), tuple(sorted((i, k))))
                    if all(p in E and E[p] is None for p in pair):
                        if not survives(board, E, pair):
                            return True
            return False
        assert can_tie(), (board, types, E)
        counts['equal'] += 1
    print(m, 'crossings', dict(counts))


if __name__ == '__main__':
    fans()
    for size in (4, 5):
        verify(size)
