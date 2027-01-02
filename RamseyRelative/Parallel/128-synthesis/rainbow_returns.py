"""Small finite controls for RainbowReturns, with exact sampling probabilities."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log2
from sampled_returns import conflicts, safe, subsets


def local(v, edges):
    choices = [s for s in subsets(v) if safe(s, edges)]
    for x in v:
        link = set().union(*(e for e in edges if x in e)) - {x}
        groups = {}
        for s in choices:
            groups.setdefault(tuple(sorted(s-link-{x})), []).append(s)
        for group in groups.values():
            count = len(group)-1
            mu = Q(sum(len(s & link) for s in group), len(group))
            assert sum(x in s for s in group) == 1
            if count >= 4:
                w = log2(count)
                assert w-1 <= 2*mu*log2(2+4*w*w)


def sample():
    # Parts are consecutive pairs. The graph has a rainbow triangle,
    # a two-part triangle, bare contacts, and an exterior tip.
    pairs = [(0, 2), (2, 4), (0, 4), (0, 1), (1, 2), (2, 3),
             (4, 5), (1, 5), (1, 6), (5, 6)]
    edges = list(map(set, pairs))
    v = set(range(8))
    edges.extend([{0, 7}, {2, 7}])
    part = lambda x: 2 if x == 7 else x//2
    label = lambda x: 0 if x == 7 else x % 2
    assert all(sum(e <= s for e in edges) < 6 for s in subsets(v) if len(s) == 4)
    local(v, edges)
    forbidden = conflicts(v, edges)
    p = v-{6}
    for t in [set(), {6}]:
        assert all(safe(t | {x}, forbidden) for x in p)
        d = max(len(s) for s in subsets(p) if safe(s | t, forbidden))
        mandatory = [e for e in edges if e <= p and len({part(x) for x in e}) == 2
                     and (e in forbidden or any(e | {z} in forbidden for z in t))]
        for projection in [[], [{0, 4}]]:
            cover = mandatory + projection
            rainbow = [s for s in forbidden if s <= p and len({part(x) for x in s}) == 3
                       and safe(s, cover)]
            for rho in (Q(1, 2), Q(1, 3)):
                order = cost = mass = compressed = Q(0)
                records = {(part(x), label(x)) for s in rainbow for x in s-{0, 2}}
                for colour in product(range(2), repeat=3):
                    for on in subsets(set(range(3))):
                        keep = {x for x in p if part(x) in on and colour[part(x)] == label(x)}
                        prob = (2*rho)**len(on)*(1-2*rho)**(3-len(on))/8
                        kept = [e for e in cover if e <= keep]
                        tri = [s for s in rainbow if s <= keep]
                        mass += prob
                        order += prob*len(keep)
                        cost += prob*(len(kept)+len(tri))
                        assert all({0, 2} <= s for s in tri)
                        compressed += prob*(len(kept)+bool(tri))
                        graph = kept+([{0, 2}] if tri else [])
                        for a in subsets(keep):
                            if safe(a, graph):
                                assert safe(a | t, forbidden)
                assert mass == 1 and order == rho*len(p)
                assert cost == rho**2*len(cover)+rho**3*len(rainbow)
                assert compressed == rho**2*len(cover)+rho**3*len(records)
                assert compressed < cost or projection
                assert d >= order-compressed


def control(c, n, r):
    parts = [set(range(i, min(n, i+c))) for i in range(0, n, c)]
    side = {x for x in range(n) if x % c < c//2}
    edges = []
    for a, b in combinations(parts, 2):
        rows = [[{x, y} for x in a for y in b if (x in side) != (y in side)
                 and (x-y) % (c//2) == delta] for delta in range(r)]
        for matching in rows:
            assert len(matching) == len(b)
            assert len(set().union(*matching)) == 2*len(b)
        edges.extend(e for row in rows for e in row)
    assert all(len(e & side) == 1 for e in edges)
    assert len(side) > c
    assert max(sum(x in e for e in edges) for x in range(n)) <= c


if __name__ == "__main__":
    sample()
    control(12, 65, 2)
    control(18, 108, 3)
    print("Exact colour sampling, conditional joins, local counts and pair controls passed.")
