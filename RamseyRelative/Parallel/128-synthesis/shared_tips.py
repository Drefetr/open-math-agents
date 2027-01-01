"""Frozen-conflict checks for SharedTips."""
from collections import Counter
from itertools import product
from math import log, sqrt
from random import Random
from record_splits import conflicts, e, pairs, subsets, safe, rank
from recipient_swaps import blockers, extend

stats = Counter()
rng = Random(151)


def union(sets):
    return frozenset().union(*sets)


def test(r, req, bad):
    bs = list(req.values())
    forced = union({z for z in r if blockers(z, b, bad)} for b in bs)
    cross = {e(x, y) for i, b in enumerate(bs) for a in bs[:i] for x in a for y in b}
    triples = {w for w in bad if w & (r-forced) and w-r in cross}
    cover = next(s for s in subsets(union(triples)) if all(w & s for w in triples))
    return cover, union(triples) & r


def screen(r, t, bad, edges, h):
    c, d = len(r), len(r)-len(t)
    u = r
    while True:
        opts = [(a, b) for x in t for a in blockers(x, u, bad)
                for b in blockers(x, u, bad) if not a & b]
        if not opts:
            break
        a, b = rng.choice(opts)
        u = u-a-b
    assert len(r-u) <= 4*(h+d)
    deg = {x:sum(e(x, z) in edges for z in r) for x in t}
    for cap in (4, 8):
        pool = {x for x in t if deg[x] <= cap}
        missed = {z for z in u if not blockers(z, pool, bad)}
        if not missed:
            continue
        v = len(missed)
        mass = 0
        for level in (2, 4, 8):
            if level > cap:
                break
            low = {x for x in t if deg[x] <= level}
            links = {w & missed for w in bad if len(w & missed) == 2 and w & low}
            assert len(links) <= c*level
            assert rank(missed, links) <= d+len(t-low)
            assert level*(d+len(t-low)) >= v*v*log(level)/(96*c)
            mass += level*len(t-low)
            stats['dyadic levels'] += 1
        assert mass <= 2*sum(deg.values())


def trial(r, banks, bad, edges):
    c = len(r)
    budget = 0
    for t in banks:
        d = c-len(t)
        h = max([0]+[c-len(extend(y, r, bad))-len(y)-d for y in subsets(t)])
        screen(r, t, bad, edges, h)
        budget += d+h
    profitable = {}
    for z in r:
        choices = {i: blockers(z, t, bad) for i, t in enumerate(banks)}
        active = {i for i in choices if choices[i]}
        for indices in subsets(active):
            if len(indices) < 2:
                continue
            for chosen in product(*(choices[i] for i in indices)):
                req = dict(zip(indices, chosen))
                cover, tips = test(r, req, bad)
                stats['tests'] += 1
                if len(cover) < len(indices)-1:
                    profitable[z] = req, cover
                else:
                    assert len(tips) >= len(indices)-1
        if z not in profitable and len(active) >= 2:
            req = {i: choices[i][0] for i in active}
            incidence = {x: set() for x in r}
            for ij in pairs(active):
                _, tips = test(r, {i:req[i] for i in ij}, bad)
                for x in tips:
                    incidence[x].update(ij)
            m = len(active)
            assert sum(map(len, incidence.values())) >= (m*log(m)-m+1)/sqrt(2)
            stats['survivors'] += 1
    load = {x: sum(e(x, z) in edges for z in r) for x in union(banks)}
    price = sum(load[x]*load[y] for i, t in enumerate(banks)
                for a in banks[:i] for x in t for y in a if e(x, y) in edges)
    assert len(profitable) <= budget+sqrt(2*budget*price)
    for family in subsets(profitable):
        if not family:
            continue
        requests = [profitable[z][0] for z in family]
        if any(e(x, y) in edges for i, b in enumerate(requests) for a in requests[:i]
               for j in b for k in a if j != k for x in b[j] for y in a[k]):
            continue
        omit, users = set(), set()
        for i in range(len(banks)):
            y = union(req.get(i, set()) for req in requests)
            users.update(y)
            omit.update(r-extend(y, r, bad))
        row = ((r-omit) | users)-union(profitable[z][1] for z in family)
        assert safe(row, bad) and c >= len(row) >= c-budget+len(family)
        stats['joint insertions'] += int(len(family) > 1)


def control():
    # Two independent binary cuts. Distinct bits cover all pairs.
    t = [frozenset((2*i, 2*i+1)) for i in range(4)]
    r = frozenset(range(8, 19))
    edges = {e(i, i+11) for i in range(8)}
    for i in range(4):
        edges.update(pairs((8, 2*i, 2*i+1)))
        for bit in (0, 1):
            edges.add(e(9+bit, 2*i+bit))
            for j in range(i):
                if (i ^ j) & (1 << bit):
                    edges.add(e(2*i+bit, 2*j+bit))
    bad = conflicts(r | union(t), edges)
    assert safe(r, bad) and rank(r | union(t), bad) == len(r)
    for group in subsets(range(4)):
        if len(group) >= 2:
            req = {i:t[i] for i in group}
            cover, tips = test(r, req, bad)
            assert len(cover) >= len(group)-1 if len(group) < 4 else len(cover) == 2
    trial(r, t, bad, edges)
    trial(r, t[:3], bad, edges)


if __name__ == '__main__':
    control()
    v = frozenset(range(10))
    for _ in range(220):
        edges = set()
        for a in pairs(v):
            if rng.random() < .43 and not any(all(b in edges | {a} for b in pairs(a | z))
                                               for z in pairs(v-a)):
                edges.add(a)
        bad = conflicts(v, edges)
        c = rank(v, bad)
        r = rng.choice([s for s in subsets(v) if len(s) == c and safe(s, bad)])
        banks = []
        left = v-r
        while left:
            t = extend(set(), left, bad)
            banks.append(t)
            left -= t
        trial(r, banks, bad, edges)
    assert stats['joint insertions'] and stats['survivors']
    print(dict(stats))
