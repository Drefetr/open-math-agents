"""Finite checks for JointProtection. No Ramsey values required."""
from itertools import combinations
from math import log2
from random import Random

from protected_payment import edge, host, optimal, price, safe, subsets


def threats(edges, sides, blocks, owners):
    s, t = map(frozenset, sides)
    bad = host(edges)
    assert safe(bad, s) and safe(bad, t)
    assert all(edge(x, y) not in edges for x, y in combinations(owners, 2))
    assert sum(map(len, blocks)) == len(set().union(*blocks))
    assert all(any(b | {x} in bad for x in owners) for b in blocks)
    nom = {}
    for a, b in ((s, t), (t, s)):
        for v in a:
            req = [q-{v} for q in bad if v in q and q-{v} <= b]
            if req:
                common = set(b).intersection(*req)
                assert common
                nom[v] = min(common)
    union = set().union(*blocks)
    live = {v for v in t if any(edge(x, v) in edges for x in owners)}
    paid = {v for v in live if nom.get(v) in union or any(nom.get(z) == v for z in union)}
    keep = live-paid
    lists = []
    for b in blocks:
        pairs = {(nom[z], v) for z in b if z in nom for v in keep
                 if frozenset((z, nom[z], v)) in bad and nom[z] != v}
        assert all(a not in keep for a, _ in pairs)
        assert all(len({a for a, y in pairs if y == v}) <= 1 for v in keep)
        lists.append(pairs)
    tested = 0
    for lost in subsets(t):
        for indices in subsets(range(len(blocks))):
            pairs = {(a, v) for i in indices for a, v in lists[i] if not lost & {a, v}}
            centers = {a for a, _ in pairs}
            # A system of distinct refund partners is necessary for this check.
            if not any({a for a, _ in p} == centers and len({v for _, v in p}) == len(centers)
                       for p in combinations(pairs, len(centers))):
                continue
            b = set().union(*(blocks[i] for i in indices))
            for cover in optimal(bad, t-lost, b):
                new = (cover-keep) | centers
                assert len(new) <= len(cover)
                w = (t-lost-new) | b
                assert safe(bad, w)
                assert price(bad, w, owners) >= len(indices)+price(bad, t, owners)-len(paid)-len(lost)
                tested += 1
    return tested, len(paid)


def sample(rng):
    n = rng.randint(1, 7)
    users = set(range(n))
    # One owner can have many blocks hitting a point. Only distinct owners matter.
    aa = [[rng.randrange(n) for _ in range(rng.randrange(12))] for _ in range(8)]
    a = [set(row) for row in aa]
    r = [{i for i in users if rng.random() < .45} for _ in a]
    size = sum(map(len, a))
    degree = sum(map(len, r))
    self_cost = sum(len(x & y) for x, y in zip(a, r))
    total = 0
    for j in range(12):
        p = 2.**(-j)
        expected = sum(p**len(b)*(1-p)**(n-len(b))*sum(bool(x & b and y & b)
                       for x, y in zip(a, r)) for b in subsets(users))
        cross = sum(min(1, p*len(x))*min(1, p*len(y)) for x, y in zip(a, r))
        assert expected <= p*self_cost+cross+1e-9
        total += cross/p
    assert total <= (size*(6+log2(1+degree/size)) if size else 0)+1e-9


if __name__ == "__main__":
    # Two disjoint threats from a triangle, another blocker of the
    # same owner, and two other owners sharing a supporter on T.
    g = {edge(*p) for p in ("xu", "xv", "uv", "ua", "ut", "at",
                             "vb", "vw", "bw", "xk", "rt", "sw", "xi", "st")}
    count, bill = threats(g, ("uvi", "abtwk"), [edge("u", "v"), {"i"}], set("xrs"))
    assert bill == 0
    # Two nominations from two different owners cost one T point.
    g = {edge(*p) for p in ("xu", "yv", "ua", "va", "za", "ub", "ab", "vc", "ac")}
    n, bill = threats(g, ("uv", "abc"), [{"u"}, {"v"}], set("xyz"))
    assert bill == 1
    # Self-incidence through a genuine diamond. The spine has
    # an internal tip b and the exterior owner x.
    g = {edge(*p) for p in ("xu", "xv", "uv", "xa", "ua", "ub", "ab")}
    other, bill = threats(g, ("uv", "ab"), [edge("u", "v")], {"x"})
    assert bill == 1
    rng = Random(151)
    for _ in range(200):
        sample(rng)
    print(count+n+other, "refund checks and 200 exact thinning comparisons passed")
