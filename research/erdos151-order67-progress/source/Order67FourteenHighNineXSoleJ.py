"""High-only cut replay at an X XII with one J and no Y."""
from functools import cache
from itertools import combinations, combinations_with_replacement
import argparse

X = tuple(range(9))
J, P, Q, R, S = tuple(range(9, 14))
GENERIC = (P, Q, R, S)
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
MARK = X[-1]


def mask(nodes):
    return sum(1 << u for u in nodes)


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def add(adj, u, v):
    adj[u] ^= 1 << v
    adj[v] ^= 1 << u


def completions(adj, edges, start=0):
    if start == len(edges):
        yield tuple(adj)
        return
    u, v = edges[start]
    yield from completions(adj, edges, start + 1)
    if not adj[u] & adj[v]:
        add(adj, u, v)
        yield from completions(adj, edges, start + 1)
        add(adj, u, v)


def fill_single(adj, right, residual, weak, generic):
    row = tuple(i for i, d in enumerate(residual) if d)
    for i in row:
        add(adj, P, right[i])
    edges = tuple(combinations(generic, 2))
    if weak in X:
        for v in generic:
            if not adj[weak] & adj[v]:
                add(adj, weak, v)
                yield from completions(adj, edges)
                add(adj, weak, v)
    else:
        yield from completions(adj, edges)


def fill_double(adj, right, residual):
    forced = tuple(i for i, d in enumerate(residual) if d == 2)
    single = tuple(i for i, d in enumerate(residual) if d == 1)
    add(adj, R, S)
    for chosen in combinations(single, 3 - len(forced)):
        a = tuple(sorted(forced + chosen))
        b = tuple(sorted(forced + tuple(i for i in single if i not in chosen)))
        if a > b:
            continue
        for u, row in ((P, a), (Q, b)):
            for i in row:
                add(adj, u, right[i])
        if not adj[R] & adj[S]:
            yield tuple(adj)
        for u, row in ((P, a), (Q, b)):
            for i in row:
                add(adj, u, right[i])


def graphs(mode):
    double = mode == 'm'
    k = 4 if double else 5
    left, outside = X[:k], X[k:]
    generic = (R, S) if double else (Q, R, S)
    right = outside + generic
    pairs = tuple(combinations(range(len(right)), 2))
    weak_options = (outside[0], generic[0]) if mode == 'l' else (None,)
    for weak in weak_options:
        widths = tuple(1 if i == weak else 2 for i in right)
        for rows in combinations_with_replacement(pairs, k):
            residual = list(widths)
            for row in rows:
                for i in row:
                    residual[i] -= 1
            if min(residual) < 0 or (not double and max(residual) > 1):
                continue
            adj = [0] * 14
            for u, row in zip(left, rows):
                for i in row:
                    add(adj, u, right[i])
            if double:
                yield from fill_double(adj, right, residual)
            else:
                yield from fill_single(adj, right, residual, weak, generic)


@cache
def templates(a, d, include_m):
    forms = [(6, 0, ())]
    forms.extend((5, 1, (v,)) for v in a)
    forms.extend((5, 2, (v,)) for v in d)
    if include_m:
        forms.extend((4, 2, pq) for pq in combinations(a, 2))
    return tuple((mask(group + aux), delta, 27 + 2 * k)
                 for k, delta, aux in forms for group in combinations(X, k))


def options(adj, mode):
    degrees = tuple(a.bit_count() for a in adj)
    a = tuple(i for i in GENERIC if degrees[i] == 3)
    d = tuple(i for i in GENERIC if mode == 'd' and degrees[i] == 4)
    root = mask(X[:4] + (P, Q)) if mode == 'm' else mask(X[:5] + (P,))
    out = [[] for _ in X]
    for s, delta, cover in templates(a, d, mode == 'm'):
        if any(adj[i] & s for i in bits(s)):
            continue
        omitted = ALL ^ s
        cross = tuple(((adj[i] & s).bit_count(), i) for i in bits(omitted))
        if max(x for x, _ in cross) > 2 or sum(2 - x for x, _ in cross) != 4 - delta:
            continue
        weak = mask(i for x, i in cross if x < 2 and i != J and i in X)
        for i in bits(XM & omitted):
            if i == MARK and s != root or adj[i] & omitted:
                continue
            out[i].append((s, delta, cover, weak))
    return out


def compatible(i, a, j, b):
    return ((a[0] & b[0]).bit_count() <= 2 or
            not ((a[0] & 1 << j) or (b[0] & 1 << i)))


def joint(left, seen, total, cap):
    if total + sum(min(row[1] for row in rows) for rows in left.values()) > cap:
        return
    if not left:
        yield seen
        return
    i = min(left, key=lambda v: len(left[v]))
    for row in left[i]:
        after = {j: [other for other in rows if compatible(i, row, j, other)]
                 for j, rows in left.items() if j != i}
        if all(after.values()):
            # Foreign subset retains four per X plus deficits minus eight at J.
            yield from joint(after, seen + ((i, row),), total + row[1],
                             min(cap, row[2] + row[1] - 24))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices='mdl', nargs='?')
    args = parser.parse_args()
    for mode in args.mode or 'mdl':
        counts = [0] * 4
        for adj in graphs(mode):
            counts[0] += 1
            domains = options(adj, mode)
            if not all(domains):
                continue
            counts[1] += 1
            c_lower = 28 if mode == 'm' else sum(max(0, 6 - adj[i].bit_count()) for i in GENERIC)
            cap = (265 - 80 - c_lower) // 4 - 28
            for sol in joint(dict(enumerate(domains)), (), 0, cap):
                counts[2] += 1
                if not any(a[3] & 1 << j and b[3] & 1 << i
                           for i, a in sol for j, b in sol if i < j):
                    continue
                counts[3] += 1
        expected = {'m': (6750, 2130, 318, 0), 'd': (10725, 0, 0, 0),
                    'l': (33343, 12, 72, 0)}
        assert tuple(counts) == expected[mode], (mode, counts)
        print(mode, tuple(counts), flush=True)


if __name__ == '__main__':
    main()
