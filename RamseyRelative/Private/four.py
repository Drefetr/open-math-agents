"""Local checks for Four.md, Python 3.10+ with no third-party modules."""
from itertools import combinations
from pivot import graph, simple_tf, vertices, profile, edge
from functools import lru_cache


def pairs(n):
    yield from combinations(range(n), 2)


def projections(d):
    # Minimal obstruction checks on supports only, independently of
    # edges among the second neighbours. Branch on the first uncovered
    # (i,j,k) and exclude earlier choices to avoid repetitions.
    R = (1 << d)-1
    supports = [m for m in range(R) if 2 <= m.bit_count() <= d-3]
    req = [(1 << i | 1 << j, 1 << k) for i, j in pairs(d)
           for k in range(d) if k != i and k != j]
    options = [{s for s in supports if s & e == e and not s & f} for e, f in req]
    dis = {s: {t for t in supports if not s & t} for s in supports}
    allowed = {s: {t for t in supports if s & t not in (s, t)} for s in supports}

    def rec(old, pool):
        if any(len(dis[s] & (old | pool)) < d-s.bit_count() for s in old):
            return
        missing = [choices & pool for choices in options if not choices & old]
        if missing:
            candidates = min(missing, key=len)
        else:
            yield tuple(sorted(old))
            candidates = pool.copy()
        for s in sorted(candidates):
            pool.remove(s)
            yield from rec(old | {s}, pool & allowed[s])

    yield from rec(set(), set(supports))


def certificate(d, supports):
    # Every s having only its minimum required number of potential
    # S-neighbours must see all of them. Also force adjacency of any
    # disjoint pair with fewer than two possible common neighbours.
    n = len(supports)
    required = [0]*n
    for i, j in pairs(n):
        a, b = supports[i], supports[j]
        if a & b:
            continue
        if (any(sum(not t & x for t in supports) == d-x.bit_count() for x in (a, b))
                or sum(not t & (a | b) for t in supports) < 2):
            edge(required, i, j)
    if not simple_tf(required):
        return 'triangle'

    @lru_cache(None)
    def rank(m):
        if not m:
            return 0
        v = next(vertices(m))
        rest = m ^ (1 << v)
        return max(rank(rest), 1+rank(rest & ~required[v]))

    for i in range(d):
        avail = sum(1 << j for j, t in enumerate(supports) if not t >> i & 1)
        if rank(avail) < d-1:
            return 'noncritical'
    return 'remaining'


def test():
    for d in range(3, 7):
        families = list(projections(d))
        assert len(set(families)) == len(families)
        counts = [certificate(d, s) for s in families]
        assert 'remaining' not in counts
        print('Minimum degree, support families, triangle, noncritical edge',
              d, len(families), counts.count('triangle'), counts.count('noncritical'))



def constructed():
    # A test where the preliminary distance and edge deletion tests fail.
    from Folding.critical import critical
    from pivot import pivot, alpha, attach
    n = 13
    t = graph(n, [(i, (i+j) % n) for i in range(n) for j in (1, 5)])
    rk, _ = profile(t)
    assert simple_tf(t) and rk[-1] == 4 and critical(t, rk)
    assert all(t[i] >> j & 1 or t[i] & t[j] for i, j in pairs(n))
    assert t[1] & t[12] == 1
    j = [(s >> 2) & 1023 for s in t[2:12]]
    a, l, r = ((t[i] >> 2) & 1023 for i in (1, 0, 12))
    pivot(j, 4, a, r, l, 5-2, r)
    print('Critical diameter-two graph, core order, cap, extended order, cap', 13, 4, 17, 5)

    # Construct all-edge versions of the residual patterns at 5 and 6.
    for d in (5, 6):
        fam = next(f for f in projections(d) if d == 5 or any(x.bit_count() == 3 for x in f))
        n = 1+d+len(fam)
        h = [0]*n
        for i in range(1, d+1):
            edge(h, 0, i)
        for k, s in enumerate(fam, d+1):
            for i in vertices(s):
                edge(h, k, i+1)
            for u in range(d+1, k):
                if not fam[u-d-1] & s:
                    edge(h, k, u)
        assert simple_tf(h) and alpha(h) == d
        i = next(v+1 for v in range(d) if all(not (s >> v & 1)
                 for s in fam if s.bit_count() == 3))
        reduced = h.copy()
        reduced[0] ^= 1 << i
        reduced[i] ^= 1
        assert alpha(reduced) == d
        out = attach(h, 1, 1 << i, reduced[0], reduced[i])
        for k in range(4):
            edge(out, n+k, n+((k+1) % 4))
        assert simple_tf(out) and alpha(out) <= d+1
        assert all(out[u] & ((1 << n)-1) == h[u] for u in range(n))
        print('Residual graph, order, cap, extended order, cap', n, d, n+4, d+1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    test()
    constructed()
