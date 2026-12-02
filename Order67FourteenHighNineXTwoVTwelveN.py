"""Root a nine-X all-XII support at 4X+V+C, with two separate V."""
from functools import cache
from itertools import combinations, combinations_with_replacement
import argparse

X = tuple(range(9))
U = X[:4]
O = X[4:]
V, W, C, P, Q = range(9, 14)
SIZE = (1 << 14) - 1
XM = (1 << 9) - 1
ROOT = O[-1]
RIGHT = O + (W, P, Q)
WEAK_MODES = {'v': W, 'x': O[0], 'generic': P}


def mask(nodes):
    return sum(1 << i for i in nodes)


def bits(msk):
    while msk:
        low = msk & -msk
        yield low.bit_length() - 1
        msk ^= low


ROOT_S = mask(U + (V, C))


def cut_graphs(weak):
    demand = tuple(1 if i in (W, weak) else 2 for i in RIGHT)
    if weak == W:
        demand = tuple(0 if i == W else 2 for i in RIGHT)
    eligible_columns = tuple(i for i, d in enumerate(demand) if d)
    pairs = tuple(combinations(eligible_columns, 2))
    for rows in combinations_with_replacement(pairs, 4):
        residual = list(demand)
        for row in rows:
            for i in row:
                residual[i] -= 1
        if min(residual) < 0 or max(residual) > 2:
            continue
        double = tuple(i for i, d in enumerate(residual) if d == 2)
        if len(double) > 1:
            continue
        options = double or tuple(i for i, d in enumerate(residual) if d)
        for pv in options:
            if RIGHT[pv] == W:
                continue
            cv = tuple(i for i, d in enumerate(residual) if d - (i == pv))
            assert len(cv) == 5
            adj = [0] * 14
            for u, row in zip(U + (C, V), rows + (cv, (pv,))):
                for i in row:
                    v = RIGHT[i]
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            if weak == P:
                yield from extra_generic(adj)
            else:
                for g in (P, Q):
                    if not adj[weak] & adj[g]:
                        adj[weak] |= 1 << g
                        adj[g] |= 1 << weak
                        yield from extra_generic(adj)
                        adj[weak] ^= 1 << g
                        adj[g] ^= 1 << weak


def extra_generic(adj):
    yield tuple(adj)
    if not adj[P] & adj[Q]:
        adj[P] |= 1 << Q
        adj[Q] |= 1 << P
        yield tuple(adj)
        adj[P] ^= 1 << Q
        adj[Q] ^= 1 << P


@cache
def supports(a):
    kinds = [('Z', 6, 0, ()), ('N', 4, 2, (V, C)), ('N', 4, 2, (W, C))]
    if a is not None:
        kinds.append(('L', 5, 1, (a,)))
    return tuple((mask(group + aux), delta, label, 27 + 2 * k)
                 for label, k, delta, aux in kinds for group in combinations(X, k))


def high_options(adj):
    a = tuple(i for i in (P, Q) if adj[i].bit_count() == 3)
    assert len(a) <= 1
    domains = [[] for _ in X]
    for s, d, label, cover in supports(a[0] if a else None):
        if any(adj[i] & s for i in bits(s)):
            continue
        off = SIZE ^ s
        cross = [((adj[i] & s).bit_count(), i) for i in bits(off)]
        if max(x for x, _ in cross) > 2 or sum(2 - x for x, _ in cross) != 4 - d:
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=WEAK_MODES, nargs='?')
    args = parser.parse_args()
    for name in (args.mode,) if args.mode else WEAK_MODES:
        counts = [0, 0, 0]
        for adj in cut_graphs(WEAK_MODES[name]):
            counts[0] += 1
            domains = high_options(adj)
            if not all(domains):
                continue
            counts[1] += 1
            for _ in joint(dict(enumerate(domains))):
                counts[2] += 1
        expected = {'v': (11370, 0, 0), 'x': (17952, 0, 0), 'generic': (15900, 0, 0)}
        assert tuple(counts) == expected[name], (name, counts)
        print(name, tuple(counts), flush=True)


if __name__ == '__main__':
    main()
