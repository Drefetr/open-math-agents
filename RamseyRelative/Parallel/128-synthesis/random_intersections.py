"""Local regression checks for RandomIntersections.md. Standard library only."""
from functools import lru_cache
from itertools import combinations, product
from math import comb, exp, log, log1p
from random import Random


def bounds():
    # Illustrative floating-point estimate of (2) for singleton sides.
    h, l, s = 320, 460, 221
    p = 2*sum(comb(l, i) for i in range(h+1, l+1))/2**l
    tails = []
    for r in range(2, s+1):
        # Each coordinate is constant with probability 2^(1-r).
        # Avoid powers of large integers by a geometric upper bound on the tail.
        a = h+2-r
        den = 2**(r-1)
        ratio = (l-a)/((a+1)*(den-1))
        assert ratio < 1
        first = log(comb(l, a))-a*log(den)+(l-a)*log1p(-1/den)
        tails.append(exp((log(s*comb(s, r))+first-log1p(-ratio))/r))
    print("finite witness lower estimate", 1-p-max(tails))
    assert p+max(tails) < .1


def weighted():
    rng = Random(151)
    for _ in range(80):
        sides = [(rng.randrange(1, 5), rng.randrange(1, 5)) for i in range(5)]
        words = [rng.randrange(32) for _ in range(6)]
        for r in range(2, 7):
            for group in combinations(words, r):
                omitted = [{(j, b, a) for j, size in enumerate(sides)
                            for b in [(w >> j) & 1] for a in range(size[b])}
                           for w in group]
                actual = len(set.intersection(*omitted))
                common = sum(size[b] for j, size in enumerate(sides)
                             for b in (0, 1) if all((w >> j) & 1 == b for w in group))
                assert actual == common
                # Include within-block link edges and edges to private
                # neighbours. Any active pair meets a common omission.
                fixed = set.intersection(*omitted)
                for v in set.union(*omitted):
                    for u in {v, (v[0], v[1], 0), (-1, v[1], 0)}:
                        if all({u, v} & row for row in omitted):
                            assert {u, v} & fixed
    print("weighted intersections and link blockers passed")


def surgery(gated):
    h, n, m = 6, 8, 14
    adj = {}

    def node():
        i = len(adj)
        adj[i] = set()
        return i

    def edge(i, j):
        adj[i].add(j)
        adj[j].add(i)

    def tree(leaves):
        if len(leaves) < 2:
            return
        a, b = node(), node()
        edge(a, b)
        for x, side in [(a, leaves[::2]), (b, leaves[1::2])]:
            for y in side:
                edge(x, y)
            tree(side)

    o, x = node(), node()
    ordinary = n if gated else n-1
    live, deleted = [], set()
    for i in range(m):
        a, b = node(), node()
        edge(o, a)
        edge(a, b)
        edge(b, x)
        if i < n:
            live.append((a, b))
        else:
            deleted.add(a)
        if i >= ordinary:
            c, d, f = node(), node(), node()
            for v, w in [(a,c),(c,d),(d,f),(f,b)]:
                edge(v,w)
            guard = c
    if gated:
        for side in zip(*live):
            candidates = []
            for y in side:
                z = node()
                candidates.append(z)
                edge(z, y)
            tree(candidates)
    original = set(adj)

    @lru_cache(None)
    def alpha(t):
        if not t:
            return 0
        for y in t:
            if len(adj[y] & t) <= 1:
                return 1 + alpha(t-{y}-adj[y])
        comp = {min(t)}
        while True:
            extend = comp | (set().union(*(adj[y] for y in comp)) & t)
            if extend == comp:
                break
            comp = extend
        if comp != t:
            return alpha(t-comp)+alpha(frozenset(comp))
        y = max(t, key=lambda v: len(adj[v] & t))
        return max(1+alpha(t-{y}-adj[y]), alpha(t-{y}))

    cap = alpha(frozenset(original))
    assert cap-2-alpha(frozenset(original-{o,x}-adj[o]-adj[x])) == h
    base = (adj[o] | adj[x])-deleted
    edge(o,x)
    alpha.cache_clear()
    kept = frozenset(original-deleted)
    assert alpha(kept) == cap

    def row(w):
        return base-{pair[int(i in w)] for i, pair in enumerate(live)}

    if gated:
        for w in product((False, True), repeat=n):
            if 2 <= sum(w) <= h:
                neighbours = row({i for i, b in enumerate(w) if b})
                assert alpha(kept-neighbours) == cap
                assert alpha(kept-neighbours-{guard}) < cap
    words = [{j for j in range(n) if (i & j).bit_count() % 2} for i in range(1,n)]
    words[0] = set(range(n))-words[0]
    sites = set()
    for w in words:
        z = node()
        sites.add(z)
        for v in row(w) | ({guard} if gated else set()):
            edge(z, v)
    out = kept | sites
    assert len(out) == len(original)+1
    assert all(not (adj[v] & adj[w] & out) for v in out for w in adj[v] & out)
    for r in range(1, n):
        for group in combinations(words, r):
            if r >= 2:
                assert n-len(set.union(*group))+len(set.intersection(*group)) <= h+1-r
        for group in combinations(sites, r):
            assert r+alpha(kept-set().union(*(adj[z] for z in group))) <= cap
    print("gated" if gated else "plain", "rank", cap, "order gain", len(out)-len(original))


if __name__ == "__main__":
    bounds()
    weighted()
    surgery(False)
    surgery(True)
