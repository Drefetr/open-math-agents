"""Direct checks of MatchedMaxima on small physical graphs."""
from collections import Counter
from itertools import combinations, product
from random import Random

from candidate_reset import compatible, safe
from class_concentration import attach, table
from contact_tables import edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from trace_omissions import independent_rank


def largest(family, key=len):
    family = list(family)
    m = max(map(key, family))
    return [s for s in family if key(s) == m]


def matchings(F, nodes):
    if not nodes:
        yield set()
        return
    i = min(nodes)
    rest = nodes-{i}
    yield from matchings(F, rest)
    for j in rest & F[i]:
        for M in matchings(F, rest-{j}):
            yield M | {(i, j)}


def check(base, links, sizes, Q, stats, rng):
    assert triangle_free(Q)
    W = set(base)
    g = attach(base, [x for x, a in zip(links, sizes) for _ in range(a)])
    owners, h = [], len(W)
    for a in sizes:
        owners.append(set(range(h, h+a)))
        h += a
    P = set(g)-W
    bans = conflicts(g)
    c = max(table(g, W).values())
    d = c-max(len(S)+len(P) for S in subs(W) if safe(S | P, bans))
    old = [S for S in combinations(g, c) if safe(set(S), bans)]
    U = set().union(*links)
    who = {x: i for i, row in enumerate(links) for x in row}
    assert sum(map(len, links)) == len(U)
    F = {x: set() for x in U}
    for e in bans:
        if e <= U:
            x, y = rng.choice([(x, y) for x, y in combinations(e, 2)
                               if who[x] != who[y]])
            edge(F, x, y)
    for x in U:
        if not g[x] & links[who[x]]:
            for y in g[x] & U:
                edge(F, x, y)
    Ms = largest(matchings(F, U))
    Js = largest(s for s in subs(U) if all(not F[v] & s for v in s))
    for J in Js:
        if len(links) == 2:
            assert all(len(M) == len(U-J) and
                       all(len({x, y}-J) == 1 for x, y in M) for M in Ms)
        Z = set()
        for z in W-U:
            if not g[z] & (Z | U) and rng.randrange(2):
                Z.add(z)
        out = attach(g, [J | Z])
        site = max(out)
        for i in Q:
            for j in Q[i]:
                for x, y in product(owners[i], owners[j]):
                    edge(out, x, y)
        after = conflicts(out)
        seen = set()
        for points in old:
            T = frozenset(points)
            I = frozenset(i for i in Q if T & owners[i])
            if compatible(g, J | Z, T) and all(not Q[i] & I for i in I):
                seen.add((T, I))
        assert {T for T, _ in seen} == {
            frozenset(o) for o in combinations(g, c) if safe(set(o) | {site}, after)}
        assert bans <= after
        stats['installations'] += 1
        if not seen:
            stats['gains'] += 1
            continue
        for T, I in largest(seen, lambda z: len(z[1])):
            assert all(owners[i] <= T for i in I)
            total, choices = 0, []
            for i in Q.keys()-I:
                v = min(owners[i])
                blocks = [e-{v} for e in bans if v in e and e-{v} <= T]
                def hits(s):
                    return all(s & e for e in blocks)
                tau = min(len(s) for s in subs(links[i] & T) if hits(s))
                assert tau >= sizes[i]+int(not Q[i] & I)
                total += tau
                minimal = [s for s in subs((links[i] & T)-J)
                           if hits(s) and all(not hits(s-{x}) for x in s)]
                assert minimal and all(len(s) >= tau for s in minimal)
                choices.append(minimal)
            assert total >= len(P)-sum(sizes[i] for i in I)+d
            for cs in product(*choices):
                C = set().union(*cs)
                good = [M for M in Ms if C <= {v for pair in M for v in pair}]
                assert good and (len(links) != 2 or len(good) == len(Ms))
                if all(any({x, y} <= C for x, y in M) for M in good):
                    stats['forced double'] += 1
                for M in good:
                    for x, y in M:
                        if {x, y} <= C:
                            assert (g[x] & g[y])-T
            stats['witnesses'] += 1
            stats['undominated'] += any(not Q[i] & I for i in Q.keys()-I)


def double_shortage(a, b):
    h = a+b+2
    L, R = set(), set()
    base = graph(5*h, [])
    centres = set(range(h))
    leaves = set(range(h, 3*h))
    for i in centres:
        own, other = (L, R) if i < a+1 else (R, L)
        own.add(i)
        for v in [h+2*i, h+2*i+1]:
            other.add(v)
            edge(base, i, v)
            edge(base, v, v+2*h)
    g = attach(base, [L]*a+[R]*b)
    out = attach(g, [leaves])
    for x, y in product(range(5*h, 5*h+a), range(5*h+a, len(g))):
        edge(out, x, y)
    assert triangle_free(out)
    for G, expected in [(g, 3*h), (out, 3*h+1), (attach(g, [L]), 3*h)]:
        assert independent_rank(G)((1 << len(G))-1) == expected
    assert independent_rank(g)(sum(1 << v for v in set(base)-(L | R)))+a+b == 3*h-2


if __name__ == '__main__':
    double_shortage(1, 1)
    double_shortage(2, 3)
    print('Both missing-group controls passed')
    stats, rng = Counter(), Random(151)
    tri = graph(6, [e for i in [0, 3] for e in combinations(range(i, i+3), 2)])
    check(tri, [{0, 3}, {1, 4}, {2, 5}], [1]*3, graph(3, []), stats, rng)
    for _ in range(145):
        p = rng.choice([2, 3, 4])
        base = graph(6, [])
        for x, y in combinations(base, 2):
            if rng.random() < .38 and all(not base[v] & base[x] & base[y]
                                          for v in base[x] & base[y]):
                edge(base, x, y)
        links = [{i} for i in range(p)]
        for x in range(p, len(base)):
            row = rng.choice(links)
            if not any(base[x] & base[y] & row for y in base[x] & row):
                row.add(x)
        Q = graph(p, [])
        for x, y in combinations(Q, 2):
            if (p == 2 or rng.random() < .6) and not Q[x] & Q[y]:
                edge(Q, x, y)
        check(base, links, [rng.randint(1, 2) for _ in links], Q, stats, rng)
    print(dict(stats))
    assert all(stats[x] for x in ['installations', 'gains', 'witnesses',
                                  'forced double', 'undominated'])
