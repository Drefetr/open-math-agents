"""Local tests of ExchangeMatching, including arbitrary base matchings."""
from itertools import product
from random import Random
from collections import Counter
from record_splits import e, conflicts, safe, rank, pairs, subsets

stats = Counter()
rng = Random(151)


def projections(s, t, p, f):
    opts = []
    for a in f:
        if not a <= s | t | p:
            continue
        l, r, x = a & s, a & t, a & p
        if l and r:
            opts.append(list(product(l, r)))
        elif l:
            opts.append(list(product(l, x)))
        else:
            opts.append(list(product(x, r)))
        if len(x) == 2:
            stats['two-label tips'] += 1
        assert opts[-1]
    for choices in product(*opts):
        yield set(choices)


def maxima(edges):
    # Small local projections only. L and R labels are separate by position.
    ans = [set()]
    for edge in sorted(edges):
        ans += [m | {edge} for m in ans if all(
            a != edge[0] and b != edge[1] for a, b in m)]
    n = max(map(len, ans))
    return [m for m in ans if len(m) == n]


def paths(base, full, p):
    adj = {}
    for a, b in base ^ full:
        u, v = (0, a), (1, b)
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    count = 0
    while adj:
        stack, ends = [next(iter(adj))], []
        while stack:
            u = stack.pop()
            if u in adj:
                nbrs = adj.pop(u)
                if len(nbrs) == 1:
                    ends.append(u)
                stack.extend(nbrs)
        if ends and all(v in p for _, v in ends):
            assert len(ends) == 2 and ends[0][0] != ends[1][0]
            count += 1
    return count


def check(s, t, x, f):
    c = rank(s | t | x, f)
    best = 0
    for p in subsets(x):
        if not safe(p, f):
            continue
        for edges in projections(s, t, p, f):
            a = maxima({(u, v) for u, v in edges if u in s and v in t})
            b = maxima(edges)
            if len(p) >= 2 and a[0] and rng.randrange(8) == 0:
                m = a[0]
                z = {min(m)}
                q = p-{min(p)}
                i, j = min(m)
                reduced = {(u, v) for u, v in edges
                           if u in (s | q)-{i} and v in (t | q)-{j}}
                assert len(maxima({h for h in reduced
                                  if h[0] in s and h[1] in t})[0]) == len(m-z)
                for n in maxima(reduced):
                    assert paths(m-z, n, q) >= len(q)+len(m-z)-c
                    stats['joint restrictions'] += 1
            best = max(best, len(s)+len(t)+len(p)-len(b[0]))
            for m, n in product(a, b):
                k = paths(m, n, p)
                assert k >= len(p)+len(m)-c
                stats['matching comparisons'] += 1
                stats['routed paths'] += k
    assert best == c
    stats['rank identities'] += 1


def local():
    # Triangle entirely across the two labels and a base point.
    check({0}, {1}, {2, 3}, {frozenset((0, 2, 3))})
    for _ in range(450):
        v = set(range(8))
        edges = set()
        for a in pairs(v):
            if rng.random() < .38:
                try:
                    conflicts(v, edges | {a})
                except AssertionError:
                    continue
                edges.add(a)
        f = conflicts(v, edges)
        s, t = set(), set()
        for i in range(6):
            w = s if i % 2 else t
            if safe(w | {i}, f):
                w.add(i)
        check(s, t, v-s-t, f)


def control():
    for k in range(2, 6):
        p, q, z, b = range(4)
        a = set(range(4, 2*k+4, 2))
        t = {i+1 for i in a}
        v = set(range(2*k+4))
        edges = {e(p, q), e(q, b), e(p, z), e(z, max(a)), e(p, 4)}
        edges.update(e(i, i+1) for i in range(4, 2*k+3))
        assert conflicts(v, edges) == edges and rank(v, edges) == k+2
        w = v-{p, q, z}
        for s in subsets(w):
            if safe(s, edges):
                reserve = (t | {b})-s
                cover = a & s
                assert all(h & cover for h in edges if h <= s | reserve | {p})
                assert len(cover) <= len(reserve)
        bad = a | {b}
        assert all(not safe(bad | {u}, edges) for u in v-bad)
        gains = [h for h in subsets(v-{z}) if len(h) > len(bad) and safe(h, edges)]
        assert gains == [t | {p, b}]
        stats['forced long exchanges'] += 1


if __name__ == '__main__':
    local()
    control()
    assert stats['two-label tips'] and stats['routed paths']
    print(dict(stats))
