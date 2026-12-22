"""Necessary rooted high projections for g=2, no Y, and an X XIII."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import sys

X = tuple(range(8))
ROOT = 0
U = (1, 2, 3, 4, 5)
O = (6, 7)
V = (8, 9)
GEN = (10, 11, 12, 13)
PIVOT = GEN[0]
LEFT = U + V + (PIVOT,)
RIGHT = (ROOT,) + O + GEN[1:]
XM = (1 << 8) - 1
LOW_BARE = (1 << 10) - 1
ALL = (1 << 14) - 1


def mask(vertices):
    return sum(1 << x for x in vertices)


def vertices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


ROOT_SUPPORT = mask(LEFT)
CUT_ROWS = [tuple(combinations(range(6), i)) for i in range(4)]


def projections(pivot_degree):
    for added in product(range(pivot_degree + 1), repeat=3):
        if sum(added) != pivot_degree:
            continue
        target = (2, 2, 2) + tuple(2 + value for value in added)
        for x_rows in combinations_with_replacement(CUT_ROWS[2], 5):
            remaining = list(target)
            for pair in x_rows:
                for column in pair:
                    remaining[column] -= 1
            if min(remaining) < 0:
                continue
            for pivot_row in CUT_ROWS[pivot_degree]:
                unused = [d - (i in pivot_row) for i, d in enumerate(remaining)]
                if min(unused) < 0:
                    continue
                v_rows = tuple((i,) for i, degree in enumerate(unused) for _ in range(degree))
                assert len(v_rows) == 2
                adj = [0] * 14
                for i, row in zip(LEFT, x_rows + v_rows + (pivot_row,)):
                    for col in row:
                        j = RIGHT[col]
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                allowed = tuple((i, j) for i, j in combinations(GEN[1:], 2) if not adj[i] & adj[j])
                for edges in range(1 << len(allowed)):
                    if edges.bit_count() == 3:
                        continue
                    graph = adj.copy()
                    for k, (i, j) in enumerate(allowed):
                        if edges & 1 << k:
                            graph[i] |= 1 << j
                            graph[j] |= 1 << i
                    yield tuple(graph)


def candidate_rows():
    types = [(12, 6, (), ())]
    for v in V:
        types.extend((12, 4, (v,), ((p, 6, 5),)) for p in GEN)
        for a, c in product(GEN, repeat=2):
            if a != c:
                types.append((12, 3, (v,), ((a, 7, 3), (c, 6, 5))))
    for p in GEN:
        for c, h in [(7, 3), (6, 4), (6, 5)]:
            types.append((12, 5, (), ((p, c, h),)))
        types.append((13, 5, V, ((p, 7, -1),)))
    types.extend((12, 4, (), ((a, 7, 3), (b, 7, 3))) for a, b in combinations(GEN, 2))
    for n, x, lower, labels in types:
        f = (2 if n == 12 else 4) + sum(8 - c for _, c, _ in labels)
        cover = (27 + 2 * x) if n == 12 else (20 + x)
        for highs in combinations(X, x):
            named = highs + lower + tuple(v for v, _, _ in labels)
            yield n, mask(named), named, x, lower, labels, f, cover


ROWS = tuple(candidate_rows())


@lru_cache(maxsize=None)
def candidates_by_degrees(degrees):
    h = dict(zip(GEN, degrees))
    screened = []
    for n, support, members, x, leaves, labels, f, cover in ROWS:
        if any((t >= 0 and h[v] != t) or (t < 0 and h[v] > 3) or
               (v == PIVOT and c != 7) for v, c, t in labels):
            continue
        possible = XM & ~support
        if n != 13 or support != ROOT_SUPPORT:
            possible &= ~(1 << ROOT)
        if not possible:
            continue
        grade = 10 * x + 9 * len(leaves) + sum(c + h[v] for v, c, _ in labels)
        slack = grade - (60 if n == 12 else 75)
        if slack < 0:
            continue
        deficit = sum(8 - c for _, c, _ in labels)
        cap = (4 if n == 12 else 1) - deficit
        known_low_bare = mask(v for v, c, _ in labels
                              if (h[v], c) in ((3, 7), (5, 6)))
        screened.append((support, members, possible, slack, cap, known_low_bare,
                         n - 10, f, cover))
    return tuple(screened)


@lru_cache(maxsize=None)
def rows_at_mark(degrees, mark, old):
    return tuple(row for row in candidates_by_degrees(degrees)
                 if row[2] & 1 << mark and (row[0] & old) == old)


def graph_options(adj):
    degrees = tuple(adj[i].bit_count() for i in GEN)
    crossings = {}
    choices = []
    for mark in X:
        options = []
        for support, members, _, slack, cap, pure, swaps, f, cover in rows_at_mark(
                degrees, mark, adj[mark]):
            high_costs = crossings.get(support)
            if high_costs is None:
                if any(adj[i] & support for i in members):
                    high_costs = (-1, -1)
                else:
                    over = short = 0
                    for i in vertices(ALL ^ support):
                        degree = (adj[i] & support).bit_count()
                        over += max(0, degree - 2)
                        short += max(0, 2 - degree)
                    high_costs = (over, short)
                crossings[support] = high_costs
            over, short = high_costs
            if over < 0 or over > slack or short > cap:
                continue
            options.append((support, pure, min(slack - over, cap - short), swaps, f, cover))
        if not options:
            return ()
        choices.append(options)
    return choices


def compatible(i, x, j, y):
    s, p, low, swaps, _, _ = x
    t, q, low_other, swaps_other, _, _ = y
    common = (s & t & (LOW_BARE | p | q)).bit_count()
    return ((not s & 1 << j or common <= swaps_other + low) and
            (not t & 1 << i or common <= swaps + low_other))


def simultaneous(opts):
    if not all(opts):
        return ()
    root, = opts[ROOT]
    for i in X[1:]:
        opts[i] = [o for o in opts[i] if compatible(ROOT, root, i, o)]
    if not all(opts):
        return ()
    order = sorted(X[1:], key=lambda i: len(opts[i]))
    chosen = {ROOT: root}
    mins = {i: min(opt[4] for opt in opts[i]) for i in order}
    result = []

    def go(todo, cost):
        if not todo:
            if all(cost - opt[4] <= opt[5] for opt in chosen.values()):
                result.append(tuple(chosen[i] for i in X))
            return
        i, *rem = todo
        remainder = sum(mins[j] for j in rem)
        for opt in opts[i]:
            if cost + opt[4] + remainder - root[4] > root[5]:
                continue
            if any(not compatible(i, opt, j, other) for j, other in chosen.items()):
                continue
            chosen[i] = opt
            go(rem, cost + opt[4])
            del chosen[i]

    go(order, root[4])
    return result


EXPECTED = {
    0: (3624, 0, 0, 0),
    1: (43365, 0, 0, 0),
    2: (125445, 9, 0, 0),
    3: (144009, 2241, 0, 0),
}


def main():
    for pivot_degree in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else range(4)):
        tally = Counter()
        for graph in projections(pivot_degree):
            tally['graphs'] += 1
            opts = graph_options(graph)
            if not opts:
                continue
            tally['local'] += 1
            surviving = simultaneous(opts)
            if surviving:
                tally['graphs with joint'] += 1
                tally['joint'] += len(surviving)
                if tally['graphs with joint'] <= 20:
                    print('SURVIVOR', graph, surviving, flush=True)
        result = tuple(tally[name] for name in ('graphs', 'local', 'graphs with joint', 'joint'))
        assert result == EXPECTED[pivot_degree], (pivot_degree, result)
        print(f"positive high degree {pivot_degree}: {result}", flush=True)


if __name__ == '__main__':
    main()
