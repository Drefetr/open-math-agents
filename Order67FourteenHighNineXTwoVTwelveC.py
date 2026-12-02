"""Root a nine-X all-XII support at 5X+C, with two separate V."""
from functools import cache
from itertools import combinations, combinations_with_replacement

X = tuple(range(9))
U = X[:5]
O = X[5:]
V, W, C, P, Q = range(9, 14)
SIZE = (1 << 14) - 1
XM = (1 << 9) - 1
ROOT = O[-1]
RIGHT = O + (V, W, P, Q)
DEMAND = (2, 2, 2, 2, 1, 1, 3, 2)


def mask(nodes):
    return sum(1 << i for i in nodes)


def bits(msk):
    while msk:
        low = msk & -msk
        yield low.bit_length() - 1
        msk ^= low


ROOT_S = mask(U + (C,))


def root_cuts():
    pairs = tuple(combinations(range(len(RIGHT)), 2))
    for rows in combinations_with_replacement(pairs, 5):
        residual = list(DEMAND)
        for row in rows:
            for i in row:
                residual[i] -= 1
        if min(residual) < 0 or max(residual) > 1:
            continue
        cv = tuple(i for i, d in enumerate(residual) if d)
        assert len(cv) == 5
        adj = [0] * 14
        for u, row in zip(U + (C,), rows + (cv,)):
            for i in row:
                v = RIGHT[i]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        yield tuple(adj), P
        if not adj[P] & adj[Q]:
            adj[P] |= 1 << Q
            adj[Q] |= 1 << P
            yield tuple(adj), Q


@cache
def supports(a):
    rows = []
    for label, k, delta, aux in (('Z', 6, 0, ()), ('L', 5, 1, (a,)),
                                  ('G', 5, 2, (C,)), ('N', 4, 2, (V, C)),
                                  ('N', 4, 2, (W, C))):
        for group in combinations(X, k):
            rows.append((mask(group + aux), delta, label, 27 + 2 * k))
    return tuple(rows)


def high_options(adj, a):
    domains = [[] for _ in X]
    for s, d, label, cover in supports(a):
        if any(adj[i] & s for i in bits(s)):
            continue
        off = SIZE ^ s
        cross = [((adj[i] & s).bit_count(), i) for i in bits(off)]
        if sum(max(0, x - 2) for x, _ in cross) != (label == 'G'):
            continue
        if sum(max(0, 2 - x) for x, _ in cross) != 4 - d:
            continue
        for i in bits(XM & off):
            if i == ROOT and s != ROOT_S or adj[i] & off:
                continue
            domains[i].append((s, 2 + d, cover))
    return domains


def compatible(i, a, j, b):
    return ((a[0] & b[0]).bit_count() <= 2 or
            not ((a[0] & 1 << j) or (b[0] & 1 << i)))


def joint(domains, seen=(), total=0, ceiling=42):
    if total + sum(min(row[1] for row in rows) for rows in domains.values()) > ceiling:
        return
    if not domains:
        yield seen
        return
    i = min(domains, key=lambda j: len(domains[j]))
    for row in domains[i]:
        after = {j: tuple(other for other in rows if compatible(i, row, j, other))
                 for j, rows in domains.items() if j != i}
        if all(after.values()):
            yield from joint(after, seen + ((i, row),), total + row[1],
                             min(ceiling, row[2] + row[1]))


def main():
    counts = [0, 0, 0]
    for adj, a in root_cuts():
        counts[0] += 1
        domains = high_options(adj, a)
        if not all(domains):
            continue
        counts[1] += 1
        for _ in joint(dict(enumerate(domains))):
            counts[2] += 1
    assert tuple(counts) == (5342, 0, 0), counts
    print(tuple(counts), flush=True)


if __name__ == '__main__':
    main()
