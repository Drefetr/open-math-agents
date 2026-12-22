"""Necessary terminal choices with nine X, four V and a sole Y."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


X = tuple(range(9))
V = tuple(range(9, 13))
Y = 13
ROOT_X = X[:5]
ROOT_V = V[:3]
LEFT = ROOT_X + ROOT_V
RIGHT = (Y,) + X[5:] + V[3:]
TARGET = (4, 2, 2, 2, 2, 1)
ALL = (1 << 14) - 1
HIGH_GRADES = (10,) * 9 + (9,) * 4 + (11,)


def mask(vertices):
    return sum(1 << v for v in vertices)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


X_MASK = mask(X)
ROOT = (mask(LEFT), 0, 2, 4, 25)


def cuts():
    pairs = tuple(combinations(range(6), 2))
    for rows in combinations_with_replacement(pairs, len(ROOT_X)):
        remaining = list(TARGET)
        for row in rows:
            for column in row:
                remaining[column] -= 1
        if min(remaining) < 0:
            continue
        leaves = tuple((i,) for i, count in enumerate(remaining) for _ in range(count))
        assert len(leaves) == len(ROOT_V)
        adjacency = [0] * 14
        for vertex, row in zip(LEFT, rows + leaves):
            for index in row:
                mate = RIGHT[index]
                adjacency[vertex] |= 1 << mate
                adjacency[mate] |= 1 << vertex
        yield tuple(adjacency)


def support_rows():
    profiles = ((12, 6, 0, False), (12, 4, 1, True),
                (13, 5, 3, False), (13, 4, 4, False), (13, 3, 4, True))
    for order, nx, nv, uses_y in profiles:
        for xs, vs in product(combinations(X, nx), combinations(V, nv)):
            chosen = xs + vs + ((Y,) if uses_y else ())
            grade = sum(HIGH_GRADES[v] for v in chosen)
            cap = (4 if order == 12 else 1) - uses_y
            slack = grade - (60 if order == 12 else 75)
            exclusive = (2 if order == 12 else 4) + uses_y
            cover = (27 + 2 * (nx + uses_y) if order == 12 else 20 + nx + uses_y)
            yield mask(chosen), chosen, cap, slack, order - 10, exclusive, cover


ROWS = tuple(support_rows())


def compatible(i, first, j, second):
    s, low, moves, _, _ = first
    t, low_other, other_moves, _, _ = second
    common = (s & t).bit_count()
    return ((not s & (1 << j) or common <= other_moves + low) and
            (not t & (1 << i) or common <= moves + low_other))


def support_options(adjacency):
    options = [[] for _ in X]
    for support, members, cap, slack, moves, exclusive, cover in ROWS:
        if any(adjacency[v] & support for v in members):
            continue
        marks = tuple(i for i in bits(X_MASK & ~support) if adjacency[i] & ~support == 0)
        if not marks:
            continue
        crossing = tuple((adjacency[i] & support).bit_count() for i in bits(ALL ^ support))
        excess = sum(max(0, d - 2) for d in crossing)
        shortage = sum(max(0, 2 - d) for d in crossing)
        if excess > slack or shortage > cap:
            continue
        option = (support, min(slack - excess, cap - shortage), moves, exclusive, cover)
        for i in marks:
            if compatible(i, option, Y, ROOT):
                options[i].append(option)
    return options


def joint_supports(options):
    if not all(options):
        return
    order = sorted(X, key=lambda i: len(options[i]))
    minimum = [min(row[3] for row in options[i]) for i in order]
    assigned = {}

    def visit(depth, total):
        if total + sum(minimum[depth:]) > ROOT[4]:
            return
        if depth == len(order):
            if all(total - row[3] + ROOT[3] <= row[4] for row in assigned.values()):
                yield tuple(assigned[i] for i in X)
            return
        mark = order[depth]
        for row in options[mark]:
            if all(compatible(mark, row, j, other) for j, other in assigned.items()):
                assigned[mark] = row
                yield from visit(depth + 1, total + row[3])
                del assigned[mark]

    yield from visit(0, 0)


def main():
    counts = Counter()
    for graph in cuts():
        counts['cuts'] += 1
        options = support_options(graph)
        if all(options):
            counts['local'] += 1
        for supports in joint_supports(options):
            counts['joint'] += 1
            if counts['joint'] <= 10:
                print('joint support', graph, supports, flush=True)
    if counts != Counter(cuts=700, local=700):
        raise ValueError(f'Unexpected high-cut census: {dict(counts)}')
    print(f"{counts['cuts']} cuts, {counts['local']} locally feasible, {counts['joint']} joint choices")


if __name__ == '__main__':
    main()
