"""Finite controls for 105. Python standard library, assertions required."""
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions")

BLOCKS = [(0, 6, 23, 29), (1, 21, 44, 55), (2, 11, 8, 39)]
ANCHORS = [3, 4, 14, 16, 19, 31, 33, 45, 47]


def read60():
    data = Path(__file__).with_name('graph60.g6').read_bytes().strip()
    assert data[0] == 123 and len(data) == 296 and all(63 <= c <= 126 for c in data)
    digits = ''.join(f'{c - 63:06b}' for c in data[1:])
    rows = [set() for _ in range(60)]
    # The graph6 ordering is by larger endpoint first.
    pairs = ((j, i) for i in range(60) for j in range(i))
    for (j, i), digit in zip(pairs, digits, strict=True):
        if digit == '1':
            rows[i].add(j)
            rows[j].add(i)
    return rows


def circulant(n, steps):
    return [{(i + d * sign) % n for d in steps for sign in (-1, 1)}
            for i in range(n)]


def check_graph(rows, rank):
    n = len(rows)
    for x, row in enumerate(rows):
        assert x not in row
        for y in row:
            assert x in rows[y] and not (row & rows[y])

    # Increasing sequences of mutually nonadjacent vertices.
    forbid = [sum(1 << y for y in row) for row in rows]
    counts = [0] * (rank + 1)

    def extend(pool, depth):
        assert depth <= rank
        counts[depth] += 1
        while pool:
            b = pool & -pool
            pool -= b
            extend(pool & ~forbid[b.bit_length() - 1], depth + 1)

    extend((1 << n) - 1, 0)
    assert counts[rank] > 0

    # Independent include/exclude proof on sets, using a maximum-degree pivot.
    def reaches(pool, need):
        if need == 0:
            return True
        if len(pool) < need:
            return False
        x = max(pool, key=lambda y: len(rows[y] & pool))
        rest = pool - {x}
        return reaches(rest - rows[x], need - 1) or reaches(rest, need)

    assert not reaches(set(range(n)), rank + 1)
    print(f'order {n}, edges {sum(map(len, rows)) // 2}, alpha {rank}, tops {counts[rank]}')


def check_blocks(rows):
    I = set(ANCHORS)
    points = [i for block in BLOCKS for i in block] + ANCHORS
    assert len(points) == len(set(points)) == 21
    assert all(I.isdisjoint(rows[x]) for x in I)
    for X, Y in combinations(BLOCKS, 2):
        assert all(y not in rows[x] for x in X for y in Y)
    for c, d, z, w in BLOCKS:
        assert d in rows[c] and I.isdisjoint(rows[c] | rows[d])
        assert {z, w} <= rows[c] | rows[d]
        assert rows[z] & rows[w] <= rows[c] | rows[d]
        print(f'edge {c}-{d}, anchor traces {sorted(rows[z] & I)}, {sorted(rows[w] & I)}')


def check_table():
    edges = [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (4, 5)]
    masks = [set(i for i in range(6) if m >> i & 1) for m in range(64)]
    good = [s for s in masks if all(not {i, j} <= s for i, j in edges)]
    assert all(sum({i, j} <= s for i, j in edges) < 3 for s in masks if len(s) == 3)
    assert [s for s in good if len(s) >= 3] == [{0, 3, 4}, {1, 2, 5}]
    for s in good:
        left = bool(s & {0, 1, 4, 5})
        right = bool(s & {2, 3, 4, 5})
        assert len(s) <= left + right + (len(s) == 3)
    # One anchor index. Test arbitrary simultaneous demands on its right end.
    for x, y, f, r, s, t in product((False, True), repeat=6):
        if x and y or (r or s or t) and (x or y):
            continue
        right_after = y or (f and x)
        assert not (right_after and (r or s or t))
    print(f'sites: {len(good)} independent masks, {len(good) ** 3} simultaneous choices')


def check_margins():
    minima = {}
    for l in range(15, 48):
        lo, n = ((15, 97) if l == 15 else (16, 5*l + 23) if l < 20 else
                 (20, 5*l + 29) if l < 36 else (36, 5*l + 36))
        s, odd = divmod(l - 10, 2)
        margin = ((s + 1 + odd) * (n - 3*l + 1) - s*(s+1)
                  - odd*(2*s + l - 1) - (l - 1)*(l - 2))
        assert margin > 0
        minima[lo] = min(minima.get(lo, margin), margin)
    print('minimum margins by first rank', minima)


if __name__ == '__main__':
    for n, steps, k in [(5, [1], 2), (8, [1, 4], 3), (13, [1, 5], 4),
                        (35, [8, 12, 14, 17], 8)]:
        check_graph(circulant(n, steps), k)
    graph = read60()
    check_graph(graph, 12)
    check_blocks(graph)
    check_table()
    check_margins()
