"""Rooted high replay after fixing an X XII of type 3X+V+A+C."""
from functools import cache
from itertools import combinations, combinations_with_replacement

X = tuple(range(9))
U = (0, 1, 2)
O = (3, 4, 5, 6, 7, 8)
V, W, A, C, Q = range(9, 14)
SIZE = (1 << 14) - 1
XM = (1 << 9) - 1
ROOT = O[-1]


def mask(nodes):
    return sum(1 << i for i in nodes)


def bits(msk):
    while msk:
        low = msk & -msk
        yield low.bit_length() - 1
        msk ^= low


def root_cuts():
    eligible_for_x = O + (W,)
    x_pairs = tuple(tuple(pair) for pair in combinations(eligible_for_x, 2))
    for rows in combinations_with_replacement(x_pairs, 3):
        residual = {i: 2 for i in O + (Q,)} | {W: 1}
        for row in rows:
            for i in row:
                residual[i] -= 1
        if min(residual.values()) < 0:
            continue
        right = tuple(i for i, d in residual.items() if d)
        for cv in combinations(right, 5):
            for i in cv:
                residual[i] -= 1
            remaining = tuple(i for i, d in residual.items() if d)
            for av in combinations(remaining, 3):
                for i in av:
                    residual[i] -= 1
                leaves = tuple(i for i, d in residual.items() for _ in range(d))
                assert len(leaves) == 1
                if leaves != (W,):
                    adj = [0] * 14
                    for u, row in zip(U + (C, A, V), rows + (cv, av, leaves)):
                        for v in row:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                    yield tuple(adj)
                for i in av:
                    residual[i] += 1
            for i in cv:
                residual[i] += 1


@cache
def supports():
    rows = []
    for label, k, delta, aux in (('Z', 6, 0, ()), ('L', 5, 1, (A,)),
                                  ('G', 5, 2, (C,)), ('N', 4, 2, (V, C)),
                                  ('N', 4, 2, (W, C)), ('R', 3, 3, (V, A, C)),
                                  ('R', 3, 3, (W, A, C))):
        for group in combinations(X, k):
            rows.append((mask(group + aux), delta, label, 27 + 2 * k))
    return tuple(rows)


ROOT_S = mask(U + (V, A, C))


def high_options(adj):
    pairs = [[] for _ in X]
    for s, d, label, cover in supports():
        if any(adj[i] & s for i in bits(s)):
            continue
        off = SIZE ^ s
        crossing = [((adj[i] & s).bit_count(), i) for i in bits(off)]
        if sum(max(0, x - 2) for x, _ in crossing) != (label == 'G'):
            continue
        if sum(max(0, 2 - x) for x, _ in crossing) != 4 - d:
            continue
        for i in bits(XM & off):
            if i == ROOT and s != ROOT_S or adj[i] & off:
                continue
            pairs[i].append((s, 2 + d, cover))
    return pairs


def compatible(i, a, j, b):
    return ((a[0] & b[0]).bit_count() <= 2 or
            not ((a[0] & 1 << j) or (b[0] & 1 << i)))


def joint(domains, seen=(), total=0, ceiling=40):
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
    for adj in root_cuts():
        counts[0] += 1
        domains = high_options(adj)
        if not all(domains):
            continue
        counts[1] += 1
        for _ in joint(dict(enumerate(domains))):
            counts[2] += 1
    assert tuple(counts) == (24950, 80, 0), counts
    print(tuple(counts), flush=True)


if __name__ == '__main__':
    main()
