"""Direct support and cap checks for HubCodes, without extremal searches."""
from itertools import combinations, product


def subsets(xs):
    seq = sorted(xs)
    for k in range(len(seq)+1):
        for sub in combinations(seq, k):
            yield set(sub)


def forbidden(g):
    out = set()
    for x in g:
        for y in g[x]:
            tips = g[x] & g[y]
            if not tips:
                out.add(frozenset((x, y)))
            for z in tips:
                assert not tips & g[z]
                out.add(frozenset((x, y, z)))
    return out


def control(s):
    g = {}

    def new():
        v = len(g)
        g[v] = set()
        return v

    def join(x, y):
        g[x].add(y)
        g[y].add(x)

    blocks, guards = [], set()
    for _ in range(s):
        pair = []
        for _ in range(2):
            cycle = [new() for _ in range(5)]
            for i, x in enumerate(cycle):
                join(x, cycle[i-1])
            for x in cycle[1:4]:
                b = new()
                guards.add(b)
                join(x, b)
            pair.append(cycle)
        for i in (1, 4):
            join(pair[0][i], pair[1][i])
        blocks.append(pair)
    twins = {new() for _ in range(6*s+1)}
    for t, b in product(twins, guards):
        join(t, b)
    h = max(twins)
    p, q = new(), new()
    join(h, p)
    join(h, q)
    join(p, q)
    old = forbidden(g)
    assert len(g) == 22*s+3
    assert [f for f in old if len(f) == 3] == [frozenset((h, p, q))]
    C = 10*s+2
    # Even the largest possible d veto per pair leaves the indicated top.
    for bits in product(range(2), repeat=s):
        top = twins | {p}
        veto = set()
        for pair, bit in zip(blocks, bits):
            i, j = pair[bit], pair[1-bit]
            top.update([i[1], i[3], j[2], j[4]])
            veto.update([i[0], j[0], i[4]])
        assert not top & veto and len(top) == C and not any(f <= top for f in old)

    # Install all rows and compute the new forbidden cliques from scratch.
    sites = [new() for _ in range(s+1)]
    for k, site in enumerate(sites):
        for x in g[h]:
            join(site, x)
        for pos, pair in enumerate(blocks):
            bit = int(pos < k)
            join(site, pair[bit][0])
            join(site, pair[1-bit][4])
    for x in g.pop(h):
        g[x].remove(h)
    out = forbidden(g)
    assert len(g) == 22*s+3+s
    assert {f for f in out if len(f) == 3} == {frozenset((site, p, q)) for site in sites}
    assert {f for f in out if not f & set(sites)} == {f for f in old if h not in f}
    assert all(frozenset((site, x)) in out for site in sites for x in g[site]-{p, q})
    # Precompute all independent pentagon choices. Each private b can be
    # taken unless its old neighbour, a twin or a site is present.
    options = []
    for pair in blocks:
        region = set(sum(pair, []))
        edges = [f for f in out if f <= region]
        options.append([(U, sum(not g[b] & U for b in guards if g[b] & region))
                        for U in subsets(region) if not any(f <= U for f in edges)])
    best = 0
    for J in subsets(sites):
        banned = set().union(*(g[x]-{p, q} for x in J))
        for use_twins in (False, True):
            total = len(J)+(6*s if use_twins else 0)+(1 if J else 2)
            for choices in options:
                total += max(len(U)+(0 if J or use_twins else free)
                             for U, free in choices if not U & banned)
            assert total <= C
            best = max(best, total)
    assert best == C
    return s, C, best, 2**len(sites)


if __name__ == "__main__":
    for width in (1, 2, 4, 7):
        print("gain, original cap, output cap, site subsets", control(width))
