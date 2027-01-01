"""ExchangeVotes regressions. Frozen conflicts unless a graph is rebuilt."""
from itertools import combinations, permutations
from random import Random

from record_splits import conflicts, e, pairs, rank, safe, subsets


def matching(edges):
    if not edges:
        return []
    x = min(min(t) for t in edges)
    rest = [t for t in edges if x not in t]
    return max([matching(rest)] + [[t]+matching([s for s in rest if not t & s])
                                   for t in edges if x in t], key=len)


def exchange(b, r, cert, f):
    l = b | set(cert)
    base = rank(b | r, f)
    assert safe(l, f) and safe(r, f)
    for p, row in cert.items():
        assert row <= b | r | {p} and safe(row, f) and len(row) == base+1
    votes = {}
    for t in f:
        if len(t) != 3 or not t <= l | r:
            continue
        side = l if len(t & l) == 2 else r
        votes[t] = {p: next(iter(t & side & row)) for p, row in cert.items()
                    if t-side <= row and t & side & row}
    disputed = {t for t in votes if len(set(votes[t].values())) == 2}
    rho = len(matching(list({t & r for t in disputed})))
    h = base+len(cert)-rank(l | r, f)
    assert 0 <= h <= rho
    records = [{x, y} | (t & r) for t in disputed
               for x, y in combinations(votes[t], 2)
               if votes[t][x] != votes[t][y]]
    for paid in subsets(set(cert) | r):
        if len(paid) < h:
            assert any(not rec & paid for rec in records)
    covered = set()
    for rec in records:
        if not rec & covered:
            covered.update(rec)
    assert len(covered) >= h
    for order in permutations(cert):
        x = cert[order[0]]
        used = set()
        bills = 0
        for index, p in enumerate(order[1:], 1):
            row = cert[p]
            j = ((x | row) & l) | (x & row & r)
            i = ((x | row) & r) | (x & row & l)
            by_pair = {t & r: t for t in f if t <= i}
            by_tip = {t & r: t for t in f if t <= j}
            assert all(len(t) == 2 for t in by_pair)
            assert all(len(t) == 1 for t in by_tip)
            selected = matching(list(by_pair))
            assert len(i) <= base+len(selected)
            charges = [by_pair[pair] for pair in selected]+list(by_tip.values())
            for t in charges:
                assert t in disputed and not used & t & r
                assert any(a in votes[t] and votes[t][p] != votes[t][a]
                           for a in order[:index])
                used.update(t & r)
            bills += len(charges)
            x = j-used
            assert safe(x, f) and set(order[:index+1]) <= x
            assert len(x) >= base+index+1-bills
        assert bills <= rho
    return rho


def sharp():
    # One of each type and then both together.
    b, r, p = {0}, {1, 2}, {3, 4}
    edges = set(pairs({0, 1, 2})) | {e(1, 3), e(2, 4)}
    cert = {3: {3, 0, 2}, 4: {4, 0, 1}}
    f = conflicts(b | r | p, edges)
    assert exchange(b, r, cert, f) == 1 and rank(b | r | p, f) == 3
    f2 = conflicts({5, 6, 7}, set(pairs({5, 6, 7})))
    assert exchange(set(), {5}, {6: {5, 6}, 7: {5, 7}}, f2) == 1
    cert = {p: row | {5} for p, row in cert.items()}
    cert.update({6: {1, 2, 5, 6}, 7: {1, 2, 5, 7}})
    assert exchange(b, r | {5}, cert, f | f2) == 2
    print("Both sharp charges and their joint packing passed")


def sample():
    rng = Random(151)
    b, p, r = {0, 1, 2}, {3, 4, 5, 6}, {7, 8, 9, 10}
    v = b | p | r
    count = disputed = 0
    for _ in range(500):
        # Auxiliary private tips allow originally marked same-shore edges.
        g = {t for t in pairs(sorted(v)) if rng.random() < .24}
        if any(all(t in g for t in pairs(s)) for s in combinations(sorted(v), 4)):
            continue
        for t in list(g):
            if t <= r or t <= b | p:
                y = len(v)
                v.add(y)
                g.update(e(x, y) for x in t)
        f = conflicts(v, g)
        v = b | p | r
        if not safe(r, f) or not safe(b | p, f):
            continue
        a = rank(b | r, f)
        opt = [s for s in subsets(b | r) if len(s) == a and safe(s, f)]
        cert = {}
        for x in sorted(p):
            options = [s | {x} for s in opt if safe(s | {x}, f)]
            if options:
                cert[x] = rng.choice(options)
        if len(cert) >= 2:
            disputed += exchange(b, r, cert, f) > 0
            count += 1
    assert disputed and count > disputed
    print(count, "sampled exchange lists in all orders,", disputed, "with disputes")


def installation():
    # C8 with opposite chords as an explicit template of rank three.
    sites = set(range(8))
    template = {e(i, (i+j) % 8) for i in sites for j in (1, 4)}
    z = {0, 2, 5}
    assert safe(z, template) and conflicts(sites, template) == template
    assert rank(sites, template) == 3
    pivots = {8: 0, 9: 2, 10: 5}
    b = {11, 12}
    edges = {e(x, y) for x, y in pivots.items()}
    for h, pair in zip(sorted(b), ({13, 14}, {15, 16})):
        edges.add(frozenset(pair))
        edges.update(e(x, y) for x in pair for y in {h} | set(pivots))
    w = z | b | {13, 14, 15, 16}
    f = conflicts(w | set(pivots), edges)
    assert rank(w | set(pivots), f) == rank(w, f) == 7
    assert all(not safe(w-b-z | {p}, f) for p in pivots)
    count = 0
    for s in subsets(w):
        if not safe(s, f):
            continue
        base = b | (s & z)
        for pair in ({13, 14}, {15, 16}):
            if pair & s:
                base.add(min(pair & s))
        assert rank(b | s, f) == len(base)
        d = {p for p in pivots if pivots[p] not in s}
        assert safe(base | d, f) and len(s)+len(d) <= 7
        count += 1
    out = template | {t for t in edges if t <= w}
    assert rank(w | sites, conflicts(w | sites, out)) == 7
    assert len(w | sites)-len(w | set(pivots)) == 2
    print(count, "safe exterior tests, unchanged initial rank, gain two")


def binary_bank(d, balanced):
    pivots = set(range(d))
    b, r, tips, edges = set(), set(), set(), set()
    paths = {p: set() for p in pivots}

    def build(ids):
        if len(ids) == 1:
            return ids[0]
        split = len(ids)//2 if balanced else 1
        u, v = build(ids[:split]), build(ids[split:])
        start = d+5*len(tips)
        x, y, w, z, twin = range(start, start+5)
        tips.add(x)
        b.update([z, twin])
        r.update([x, y, w])
        edges.update(pairs({x, u, v}))
        edges.update([e(u, y), e(v, w)])
        edges.update(e(a, c) for a in (z, twin) for c in (y, w))
        for p in ids:
            paths[p].update([z, twin, y, w])
        return z

    root = build(list(range(d)))
    vertices = pivots | b | r
    f = conflicts(vertices, edges)
    assert sum(len(t) == 3 for t in f) == d-1
    assert rank(vertices, f) == len(r)+1
    assert rank(vertices-{root}, f) == rank(b | r, f) == len(r)
    cert = {p: (r ^ paths[p]) | {p} for p in pivots}
    for a, c in combinations(sorted(pivots), 2):
        assert sum(len(t) == 3 and len(t & cert[a]) == len(t & cert[c]) == 2
                   and (t & cert[a]) != (t & cert[c]) for t in f) == 1
    assert exchange(b, r, cert, f) == d-1


if __name__ == "__main__":
    for width in range(2, 5):
        for shape in (True, False):
            binary_bank(width, shape)
    print("Six tree banks with exact dispute counts passed")
    sharp()
    sample()
    installation()
