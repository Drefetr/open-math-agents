"""Exhaustive controls on abstract one-sign graphs. Standard library only."""
from collections import Counter
from itertools import combinations, product


def require(ok):
    if not ok:
        raise ValueError('failed row control')


def points(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def graph(vertices, edges):
    adj = dict.fromkeys(vertices, 0)
    for u, v in edges:
        adj[u] |= v
        adj[v] |= u
    return adj


def triangle_free(adj):
    return all(not (adj[v] & row) for row in adj.values() for v in points(row))


def subsets(adj):
    ans = [0]
    for x, row in adj.items():
        ans += [y | x for y in ans if not row & y]
    return ans


def maximum(adj):
    return max(map(int.bit_count, subsets(adj)))


direct = 'xy yz xv zv yt uv vw wt tu'
six = '01 02 03 14 25 36 45 46'


def masks():
    for names, description in [('xyzuvwt', direct), ('xyzuvwt', direct.replace('xv', '')),
                               ('0123456', six)]:
        edges = [set(e) for e in description.split()]
        require(not any(sum(e <= set(tri) for e in edges) == 3
                        for tri in combinations(names, 3)))
        groups = [[''.join(s) for s in combinations(names, k)
                   if not any(e <= set(s) for e in edges)] for k in range(2, 8)]
        print(description.split(), *[' '.join(g) for g in groups if g], sep=' | ')


def attach(adj, names, edges, rows, cap):
    """Build the actual output graph, then enumerate all independent sets."""
    nxt = 1 << max(adj).bit_length()
    sites = {name: nxt << i for i, name in enumerate(names)}
    out = dict(adj)
    out.update(graph(sites.values(), [(sites[u], sites[v]) for u, v in edges.split()]))
    for site, row in zip(sites.values(), rows, strict=True):
        out[site] |= row
        for x in points(row):
            out[x] |= site
    require(triangle_free(out) and maximum(out) <= cap)
    return out


def centres(n, b):
    """Every labelled example with a genuine shared neighbour on these parameters."""
    count = 0
    p = (1 << n) - 1
    for j, independent, tops in exteriors(n, b):
        options = [i for i in independent if hits(i, tops)]
        for h, k, d in product(options, repeat=3):
            if d & (h | k):
                continue
            for c, q, r in product(points(h & k), points(k & ~h), points(p & ~(h | k | d))):
                if not j[c] & j[q] or j[q] & d or j[r] & (h | q | j[q] | j[c]):
                    continue
                rows = [q | r | (j[c] & ~j[q]), h, j[r], k, 0, r | j[q], d]
                attach(j, 'xyzuvwt', direct, rows, b + 1)
                count += 1
    print('shared neighbour n,b,tuples', n, b, count)


def exteriors(n, b):
    labels = list(points((1 << n) - 1))
    edges = list(combinations(labels, 2))
    for k in range(len(edges) + 1):
        for selection in combinations(edges, k):
            j = graph(labels, selection)
            if not triangle_free(j):
                continue
            independent = subsets(j)
            if max(map(int.bit_count, independent)) <= b:
                yield j, independent, [i for i in independent if i.bit_count() == b]


def hits(row, traces):
    return all(row & t for t in traces)


def check(j, b, rows, E, stats):
    A, Ap, D, Dp = rows
    a, ap, c, cp = [1 << (len(j) + k) for k in range(4)]
    m = attach(j, 'aAcC', 'aC Ac', rows, b + 1)
    k = {v: row & ~E for v, row in m.items() if not v & E}
    e, f = points(E)
    B = m[e] | m[f]
    kb = [i for i in subsets(k) if i.bit_count() == b]
    require(maximum(k) <= b and hits(B, kb))
    for i in kb:
        t = i & B
        if t.bit_count() == 1:
            require(not t & (a | ap | c | cp | (A & Ap) | (D & Dp)))
            stats['private'] += 1
    stats['tuples'] += 1

    # The class 6 trigger is independent of K[B] and also allows x in E.
    for x in points(A & Ap):
        if not j[x] & E:
            attach(j, '0123456', six, [j[x], E & ~x, A, Ap, x, Dp, D], b + 1)
            stats['overlap-off-neighbours'] += 1

    def clean(mask):
        return all(not (k[x] & mask) for x in points(mask))

    # Check both proofs separately, at a and at the matched edge aC.
    for name, removed in (('one', a), ('two', a | cp)):
        T = B & ~removed
        if not clean(T):
            continue
        if name == 'two' and all(not clean(B & ~v) for v in (a, ap, c, cp)):
            stats['strict'] += 1
        if name == 'two' and not B & a and B & cp:
            # When only c' occurs, use its shore in the one-link argument.
            A, Ap, D, Dp = Dp, D, Ap, A
            a, ap = cp, c
        require(hits(T, kb))
        z = cp << 1
        l = attach(k, 'z', '', [T], b)
        if not A & Ap:
            pairs = [(a, ap)]
            stats[name + '/links'] += 1
        elif A & Ap & T:
            pairs = [(z, x) for x in points(A & Ap & T)]
            stats[name + '/erase'] += 1
        else:
            for x in points(A & Ap):
                require(not j[x] & E)
                attach(j, '0123456', six, [j[x], E & ~x, A, Ap, x, Dp, D], b + 1)
                if x & E:
                    stats[name + '/in-E'] += 1
            stats[name + '/class6'] += 1
            continue
        for u, v in pairs:
            h = dict(l)
            h[u] &= ~v
            h[v] &= ~u
            require(maximum(h) <= b and not ((u | h[u]) & (v | h[v])))
            attach(h, '0123', '01 12 23 30', [u, v, h[u], h[v]], b + 1)


def sides(n, b):
    stats = Counter()
    for j, ind, tops in exteriors(n, b):
        nears = [i for i in ind if i.bit_count() == b - 1]
        options = [s for s in ind if hits(s, tops)]
        shores = [(x, y) for x, y in product(options, repeat=2) if hits(x | y, nears)]
        pairs = [i for i in ind if i.bit_count() == 2]
        for (A, Ap), (D, Dp) in product(shores, repeat=2):
            if (A & Dp) or (Ap & D):
                continue
            mixed = [i for i in nears if not i & (A | D) or not i & (Ap | Dp)]
            for E in pairs:
                if hits(E, mixed):
                    check(j, b, (A, Ap, D, Dp), E, stats)
    print('sides n,b', n, b, dict(sorted(stats.items())))


if __name__ == '__main__':
    masks()
    centres(5, 4)
    sides(3, 3)
    sides(4, 3)
    # Nonvacuous tops with two mixed traces and no single-link cover.
    j = graph(points(63), [(1, 2), (4, 8)])
    extra = Counter()
    rows = (21, 34, 17, 42)
    A, Ap, D, Dp = rows
    tops = [i for i in subsets(j) if i.bit_count() == 4]
    nears = [i for i in subsets(j) if i.bit_count() == 3]
    require(len(tops) == 4 and all(hits(r, tops) for r in rows))
    require(hits(A | Ap, nears) and hits(D | Dp, nears))
    mixed = {i for i in nears if not i & (A | D) or not i & (Ap | Dp)}
    require(mixed == {21, 42} and hits(6, mixed))
    check(j, 4, rows, 6, extra)
    require(extra['strict'] == 1)
    print('two-link witness', dict(extra))
