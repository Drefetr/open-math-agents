"""ExchangeCovers. Direct checks with frozen conflicts and recomputed outputs."""
from math import comb
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets


def bases(u, p, bad):
    sets = [s for s in subsets(u) if safe(s | p, bad)]
    a = max(map(len, sets))
    return [s for s in sets if len(s) == a]


def direction(u, p, bad, b, d):
    stay = b-d
    return {x for x in u-stay if safe(stay | {x} | p, bad)}


def queries(u, closed, light, c, r):
    q = set()
    candidates = set(u)
    for _ in range(r):
        v = min(candidates, key=lambda y: len(closed[y] & light))
        q.add(v)
        candidates -= closed[v]
    paid = set.union(*(closed[y] & light for y in q))
    assert len(paid) <= r*(c+1)*len(light)//(len(u)-(r-1)*(c+1))
    return q, paid


def sample():
    rng = Random(151)
    directions = exchange = matches = combined = triangles = 0
    transitions = 0
    for _ in range(240):
        v = set(range(9))
        graph = set()
        closed = {i: {i} for i in v}
        for edge in pairs(sorted(v)):
            x, y = edge
            if rng.random() < .42 and safe(closed[x] & closed[y], graph):
                graph.add(edge)
                closed[x].add(y)
                closed[y].add(x)
        bad = conflicts(v, graph)
        c = rank(v, bad)
        triangles += any(len(a) == 3 for a in bad)
        p = rng.choice([s for s in subsets(v) if len(s) <= 1 and safe(s, bad)])
        u = {x for x in v-p if safe(p | {x}, bad)}
        if not u:
            continue
        if len(u) > 4 and rng.randrange(2):
            u.remove(rng.choice(sorted(u)))
        tops = bases(u, p, bad)
        b = rng.choice(tops)
        light = set()
        for d in subsets(b)[1:]:
            h = direction(u, p, bad, b, d)
            assert d <= h and len(h) <= comb(len(d)+3, 3)-1
            directions += 1
            if len(d) == 1:
                light |= h
                for t in tops:
                    assert bool(t & h) == (d <= t or any(
                        (b-d) | {x} in tops for x in t-b))
                    exchange += 1
        assert len(light) <= 3*c
        # Direct costs on the indicated domain, with the same seed.
        price = {x: min(len(d) for d in subsets(b)
                         if safe((b-d) | p | {x}, bad)) for x in u}
        assert light == {x for x in u if price[x] <= 1}
        r = 2 if len(u) > c+1 else 1
        for region in [light, {x for x in u if rng.randrange(3) == 0}]:
            q, paid = queries(u, closed, region, c, r)
            assert safe(q, graph)
            for t in tops:
                for z in subsets(q)[1:]:
                    assert len(t & set.union(*(closed[x] for x in z))) >= len(z)
                if t.isdisjoint(paid):
                    assert len(t-region) >= r
                matches += 1
        # Exact transversal threshold on this small system.
        w = next(len(z)-1 for z in subsets(u) if all(z & t for t in tops))
        block = {min(b)}
        h = direction(u, p, bad, b, block)
        # Also exercise arbitrary small exceptional regions.
        for region in [light, {min(b)}]:
            q, paid = queries(u, closed, region, c, 1)
            cost = paid | h
            if len(cost) <= w:
                t = next(t for t in tops if t.isdisjoint(cost))
                assert not block & t and len(t-region) >= 1
                assert all(not safe((b-block) | p | {x}, bad) for x in t-b)
                combined += 1
        while tops[0]:
            cut = next(z for z in subsets(u) if all(z & t for t in tops))
            nxt = bases(u-cut, p, bad)
            assert len(nxt[0])+1 == len(tops[0])
            owners = {}
            for z in cut:
                private = next(t for t in tops if t & cut == {z})
                child = private-{z}
                assert child in nxt
                owners.setdefault(child, set()).add(z)
            assert 3*len(owners) >= len(cut)
            for group in owners.values():
                assert all(edge in graph for edge in pairs(group))
            u, tops = u-cut, nxt
            transitions += 1
    print(transitions, "rank transitions")
    assert combined and triangles
    print("directions, single exchanges, Hall tests, combined, graphs with triangles:",
          directions, exchange, matches, combined, triangles)


def funded():
    # Four triangles. Each step kills one conditional rank by deleting
    # the two interchangeable non-seed points of a marked triangle.
    v = set(range(12))
    pieces = [set(range(i, i+3)) for i in range(0, 12, 3)]
    graph = set().union(*(set(pairs(a)) for a in pieces))
    bad = conflicts(v, graph)
    p = {0}
    f = pieces[0]
    c = rank(v, bad)
    assert c == 8
    u = v-p
    # Take the seed's remaining capacity first. Subsequent rank-two
    # pieces have three candidates, so use d=2 and just one step.
    d, w = 2, 2
    b = bases(u, p, bad)[0]
    h = direction(u, p, bad, b, b & f)
    assert h == f-p and all(t & h for t in bases(u, p, bad))
    u -= h
    out = u-f
    assert len(bases(u, p, bad)[0]) == c-d
    assert rank(out, conflicts(out, graph)) == c-d
    # Delta_2 >= M(2)+1 >= 6 by positive-cap gluing and the pentagon.
    assert len(v-out) == 3 < len(f)+w*(d-len(p)) < 6
    print("funded conditional cut: loss 3, rank drop 2, total budget 5")


if __name__ == "__main__":
    sample()
    funded()
