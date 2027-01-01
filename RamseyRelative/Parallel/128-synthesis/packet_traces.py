"""Finite checks for PacketTraces. Requires scipy for fractional packing."""
from itertools import product
from math import exp
from random import Random

from scipy.optimize import linprog
from record_splits import e, conflicts, safe, pairs, subsets, rank

rng = Random(151)


def packing_and_projection():
    tested = pairs_used = new_tips = 0
    for _ in range(60):
        names, v = set(range(3)), set(range(3, 9))
        edges = set()
        for a in pairs(names | v):
            if a <= names or rng.random() > .48:
                continue
            x, y = a
            common = {z for z in (names | v)-a if e(x, z) in edges and e(y, z) in edges}
            if not any(b <= common for b in pairs(common)):
                edges.add(a)
        f = conflicts(names | v, edges)
        traces = [s for s in subsets(v) if safe(s, f)]
        p = rng.choice([1, 2, 3])
        cap = max(len(s)+(p-1)*len(s & names) for s in subsets(names | v) if safe(s, f))
        for s in traces:
            blocks = [(i, a-{i}) for i in names for a in f if i in a and a-{i} <= s]
            if not blocks:
                assert len(s)+p*len(names) <= cap
                continue
            a = cap-len(s)
            rows = [[int(i == j) for i, b in blocks] for j in sorted(names)]
            rows += [[int(y in b) for i, b in blocks] for y in sorted(s)]
            res = linprog([-1]*len(blocks), A_ub=rows,
                          b_ub=[p/2]*len(names)+[1]*len(s), method="highs")
            assert res.success and -res.fun+1e-8 >= (p*len(names)-a)/2
            bad = sum(sum(x for x, (i, b) in zip(res.x, blocks) if i == j)
                      < p/4-1e-8 for j in names)
            assert bad*p <= 2*a
            pairs_used += any(len(b) == 2 and x > 0 for x, (_, b) in zip(res.x, blocks))
            tested += 1
        out = {a for a in edges if a <= v}
        sites = {(i, j) for i in names for j in range(2)}
        rows = {s: set() for s in sites}
        for i in names:
            out.add(e((i, 0), (i, 1)))
            for x in v:
                if e(i, x) in edges:
                    s = (i, rng.randrange(2))
                    rows[s].add(x)
                    out.add(e(s, x))
        g = conflicts(v | sites, out)
        assert {a for a in f if a <= v} <= g
        new_tips += any(a <= row and a in out and a not in f
                        for row in rows.values() for a in pairs(v))
        for i, j in sites:
            site = (i, j)
            assert e(site, (i, 1-j)) in g
            for a in f:
                if i in a and a-{i} <= rows[site]:
                    assert (a-{i}) | {site} in g
    assert pairs_used and new_tips
    print("LP traces, positive pair assignments, graphs with site tips:",
          tested, pairs_used, new_tips)


def weighted_moment():
    # A four-cycle with fractional edge and singleton weights.
    edges = [(i, (i+1) % 4) for i in range(4)] + [(i,) for i in range(4)]
    w = 1/3
    for choices in [({0}, {1}), ({0, 1}, {0}), ({0}, set()), ({0, 1}, {0, 1})]:
        avg = 0
        for bits in product(range(2), repeat=8):
            hits = sum(any(any(all(bits[4*j+x] == color for x in a)
                               for color in row) for j, row in enumerate(choices))
                       for a in edges)
            avg += exp(-hits*w)/256
        bound = 1
        for a in edges:
            miss = (1-len(choices[0])/2**len(a))*(1-len(choices[1])/2**len(a))
            bound *= (miss+(1-miss)*exp(-1))**w
        assert avg <= bound+1e-10
    print("Overlapping fractional lists: four weighted moment tests passed")


def control():
    # A finite local split. This tests the decoder, not asymptotic constants.
    ext, edges = set(range(16)), set()
    for i in range(4):
        x, y, z, a = range(4*i, 4*i+4)
        b = 16+i
        ext.add(b)
        edges.update([e(x, y), e(y, z), e(z, x), e(z, a), e(z, b)])
    f = conflicts(ext, edges)
    assert rank(ext, f) == 16
    for s in subsets(range(4)):
        for add in [set(), {16}]:
            if safe(s | add, f):
                assert len(s)+len(add)+len({0, 1}-s) <= 4
    rows = [{0}, {1}, {2}, {3}, {1, 2}]
    cycle = {e(i, (i+1) % 5) for i in range(5)}
    assert all(not rows[i] & rows[j] for i, j in cycle)
    for s in subsets(range(5)):
        if safe(s, cycle):
            assert len(set().union(*(rows[i] for i in s))) >= len(s)
    sites = set(range(20, 25))
    edges.update(e(i+20, j+20) for i, j in cycle)
    for i, row in enumerate(rows):
        for j in row:
            edges.update([e(i+20, 4*j), e(i+20, 4*j+1)])
    assert rank(sites | ext, conflicts(sites | ext, edges)) == 16
    # A complete request at one live class can only install four sites.
    # Two classes with a surviving matching edge forbid mixed requests.
    labels = {0, 1}
    contacts = [{2, 3}, {4, 5}]
    matching = {e(2, 4), e(3, 5)}
    for deleted in subsets(range(2, 6)):
        if len(deleted) > 1:
            continue
        valid = [s for s in subsets(labels) if s and
                 safe(set().union(*(contacts[i] for i in s))-deleted, matching)]
        assert len(valid) == 2 and all(len(s) == 1 for s in valid)
    print("Four private pairs: five split sites at unchanged rank vs four full")


if __name__ == "__main__":
    packing_and_projection()
    weighted_moment()
    control()
