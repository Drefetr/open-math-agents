"""Rooted high cut for the sole V case with one marked XIII."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import argparse

X = tuple(range(9))
U, O = X[:6], X[6:]
V, P, Q, R, S = range(9, 14)
GENERIC = (P, Q, R, S)
RIGHT = O + (Q, R, S)
PAIRS = tuple(combinations(range(6), 2))
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
MARK = O[-1]


def mask(nodes):
    return sum(1 << i for i in nodes)


def bits(msk):
    while msk:
        low = msk & -msk
        yield low.bit_length() - 1
        msk ^= low


ROOT = mask(U + (V, P))


def add(adj, i, j):
    adj[i] ^= 1 << j
    adj[j] ^= 1 << i


def complete(adj, edges, index=0):
    if index == len(edges):
        yield tuple(adj)
        return
    i, j = edges[index]
    yield from complete(adj, edges, index + 1)
    if not adj[i] & adj[j]:
        add(adj, i, j)
        yield from complete(adj, edges, index + 1)
        add(adj, i, j)


def graphs(hp, mate):
    mate_columns = (RIGHT.index(MARK),) if mate == 'center' else range(len(O), len(RIGHT))
    for x, y, z in combinations_with_replacement(range(2, 3 + hp + 1), 3):
        if x + y + z != 7 + hp:
            continue
        target = (2, 2, 2, x, y, z)
        for rows in combinations_with_replacement(PAIRS, 6):
            residual = list(target)
            for row in rows:
                for i in row:
                    residual[i] -= 1
            if min(residual) < 0 or max(residual) > 2:
                continue
            double = tuple(i for i, d in enumerate(residual) if d == 2)
            if len(double) > 1:
                continue
            leaves = double or tuple(i for i, d in enumerate(residual) if d)
            for v in leaves:
                if v not in mate_columns:
                    continue
                p = tuple(i for i, d in enumerate(residual) if d - (i == v))
                assert len(p) == hp
                adj = [0] * 14
                for u, row in zip(U + (V, P), rows + ((v,), p)):
                    for i in row:
                        add(adj, u, RIGHT[i])
                yield from complete(adj, tuple(combinations((Q, R, S), 2)))


def c_options(h):
    if h == 5:
        return (5, 6)
    return (max(c for c in range(8) if 6 <= c + h <= 11
                and (c + h < 11 or c == 6)),)


@cache
def templates(hp, hq, hr, hs, cq, cr, cs):
    h = (2,) * 9 + (1, hp, hq, hr, hs)
    c = (8,) * 10 + (7, cq, cr, cs)
    b = tuple(x + y for x, y in zip(h, c))
    pure = mask(i for i in range(14) if i <= V or (b[i], c[i]) in ((10, 7), (11, 6)))
    vertices = X + (V,) + tuple(i for i in GENERIC if b[i] >= 9)
    rows = []
    for selected in combinations(vertices, 6):
        s = mask(selected)
        d = sum(8 - c[i] for i in selected)
        grade = sum(b[i] for i in selected)
        if grade < 60 or d + (not s & (1 << V)) > 4:
            continue
        rows.append((s, d, grade - 60, 27 + 2 * (s & XM).bit_count()))
    return tuple(rows), pure


def options(adj, hg, cg):
    rows, pure = templates(*hg, *cg)
    domains = [[] for _ in X]
    domains[MARK] = [(ROOT, 0, 3, 1, 26, 0)]
    for s, d, raw, cover in rows:
        if any(adj[i] & s for i in bits(s)):
            continue
        omitted = ALL ^ s
        candidate = [i for i in bits(XM & omitted & ~(1 << MARK)) if not adj[i] & omitted]
        if not candidate:
            continue
        crossing = tuple((adj[i] & s).bit_count() for i in bits(omitted))
        sigma = sum(max(0, 2 - x) for x in crossing)
        excess = sum(max(0, x - 2) for x in crossing)
        allowance = min(4 - d - sigma, raw - excess)
        if allowance < 0:
            continue
        sv = 0 if s & (1 << V) else 2 - (adj[V] & s).bit_count()
        for i in candidate:
            shared = (s & ROOT & pure).bit_count()
            if ((ROOT & 1 << i and shared > 2) or
                    (s & 1 << MARK and shared > allowance + 3)):
                continue
            domains[i].append((s, allowance, 2, d, cover, sv))
    return domains, pure


def compatible(i, a, j, b, pure):
    shared = (a[0] & b[0] & pure).bit_count()
    return ((not a[0] & 1 << j or shared <= a[1] + b[2]) and
            (not b[0] & 1 << i or shared <= b[1] + a[2]))


def joint(left, pure, seen=(), deficit=0, short=0):
    d_low = deficit + sum(min(row[3] for row in domain) for domain in left.values())
    s_low = short + sum(min(row[5] for row in domain) for domain in left.values())
    if d_low + max(0, s_low - 8) > 10:
        return
    if not left:
        yield seen
        return
    i = min(left, key=lambda v: len(left[v]))
    for row in left[i]:
        after = {j: tuple(other for other in domain if compatible(i, row, j, other, pure))
                 for j, domain in left.items() if j != i}
        if all(after.values()):
            yield from joint(after, pure, seen + ((i, row),), deficit + row[3], short + row[5])


EXPECTED = {
    'generic': ((1208, 1304, 0, 0), (9202, 11772, 0, 0),
                (20758, 28209, 736, 0), (18419, 29189, 29, 0)),
    'center': ((255, 266, 0, 0), (1763, 2119, 0, 0),
               (3540, 4587, 90, 0), (2863, 4252, 8, 0)),
}


def check(h, mate):
    count = Counter()
    for adj in graphs(h, mate):
        count['graph'] += 1
        hg = tuple(adj[v].bit_count() for v in GENERIC)
        for cg in product(*(c_options(d) for d in hg[1:])):
            count['label'] += 1
            domains, pure = options(adj, hg, cg)
            if not all(domains):
                continue
            count['local'] += 1
            for sol in joint({i: domains[i] for i in X if i != MARK}, pure):
                count['joint'] += 1
                if count['joint'] <= 10:
                    print('residue', mate, h, adj, cg, sorted(sol), flush=True)
    observed = tuple(count[k] for k in ('graph', 'label', 'local', 'joint'))
    assert observed == EXPECTED[mate][h], (mate, h, observed)
    print(mate, h, observed, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('h', choices=range(4), type=int, nargs='?')
    parser.add_argument('--mate', choices=tuple(EXPECTED))
    args = parser.parse_args()
    mates = tuple(EXPECTED) if args.mate is None else (args.mate,)
    widths = range(4) if args.h is None else (args.h,)
    for mate in mates:
        for h in widths:
            check(h, mate)


if __name__ == '__main__':
    main()
