"""Small local checks. These controls do not assume first-failure order."""
from itertools import combinations, product
from math import exp, log
from random import Random

import numpy as np

from shared_diamond_payments import forbidden, safe, sets


def records(v, f):
    out = {i: set() for i in v}
    for r in f:
        for i in r:
            if len(r) == 2:
                out[i].add(r-{i})
            else:
                out[i].update(g for g in f if r-{i} < g and g != r)
    return out


def check_interactions():
    v = set(range(8))
    # A diamond, a triangle with unique tips, a pendant and a bare edge.
    e = {frozenset(x) for x in [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                                (2, 4), (2, 5), (4, 5), (5, 6), (6, 7)]}
    fs = forbidden(v, e)
    rec = records(v, fs)
    rng = Random(151)
    counts = [0, 0, 0]
    for u in sets(v):
        for extra in (0, 2):
            bills = {}
            for i in v-u:
                y = {i} | set(rng.sample(sorted(v-u-{i}), min(extra, len(v-u)-1)))
                rem = v-u-y
                ok = all(q & (u | y) for q in rec[i])
                now = forbidden(rem, e)
                assert ok == all(safe(t | {i}, fs) for t in sets(rem) if safe(t, now))
                if ok:
                    bills[i] = y
            a = set(bills)
            d = {p for p in e if p <= a and
                 (p in fs or any(p < f <= v-u for f in fs))}
            counts[0] += len((e-d) & {p for p in e if p <= a})

            def verify(j, deleted):
                remaining = v-deleted
                flag = forbidden(remaining, e)
                assert all(safe(t | j, fs) for t in sets(remaining) if safe(t, flag))

            ind = [j for j in sets(a) if safe(j, d)]
            for j in ind:
                verify(j, u.union(*(bills[i] for i in j)))
                counts[1] += 1
            delta = 0
            for i in a:
                n = {j for j in a if {i, j} in d}
                delta = max(delta, len(n))
                if not extra:
                    assert all(sum(x in edge and edge <= n for edge in d) <= 1 for x in n)
                j = n-bills[i]
                verify(j, u.union(bills[i], *(bills[k] for k in j)))
                counts[2] += int(not safe(j, d))
            if not extra and a:
                h = max(delta, max(map(len, ind)))
                for z in (.1, .5, 1):
                    weights = [z**len(j) for j in ind]
                    mean = sum(w*len(j) for w, j in zip(weights, ind))/sum(weights)
                    p = mean/len(a)
                    assert p+1e-10 >= z/(1+z)*exp(-h*p*(1+z)*(1+2*z))
                    t = log(h+1)
                    assert len(a) <= h*max((1+z)*exp(t)/z, h*(1+z)*(1+2*z)/t)
    assert min(counts) > 0
    return counts


def rounded(v, menus, veto):
    # Start with fractional mass on a few actual records per vertex.
    cols, p = [], []
    for i in sorted(v):
        sub = sorted((q for q in menus[i] if not q & veto[i]),
                     key=lambda q: tuple(sorted(q)))[:5]
        assert sub
        cols.extend((i, q) for q in sub)
        p.extend([1/len(sub)]*len(sub))
    p = np.array(p)
    label = np.array([[i == j for j, q in cols] for i in sorted(v)], dtype=float)
    resource = np.array([[i in q for j, q in cols] for i in sorted(v)], dtype=float)
    old = resource @ p
    moves = 0
    while True:
        ix = np.flatnonzero((p > 1e-8) & (p < 1-1e-8))
        if not len(ix):
            break
        rows = resource[:, ix]
        rows = np.vstack((label[:, ix], rows[rows.sum(axis=1) > 6]))
        rows = rows[rows.sum(axis=1) > 0]
        assert len(rows) < len(ix)
        direction = np.linalg.svd(rows, full_matrices=True)[2][-1]
        step = min(((1-p[i])/x if x > 0 else -p[i]/x)
                   for i, x in zip(ix, direction) if abs(x) > 1e-9)
        p[ix] += direction*step
        moves += 1
    p = np.rint(p)
    assert np.all(label @ p == 1) and np.all(resource @ p <= old+6+1e-7)
    return {i: q for x, (i, q) in zip(p, cols) if x}, moves


def check_rounding():
    # Complete tripartite and complete bipartite components.
    v = set(range(26))
    classes = [range(4), range(4, 8), range(8, 12)]
    e = {frozenset(p) for a, b in combinations(classes, 2) for p in product(a, b)}
    e.update(frozenset(p) for p in product(range(12, 19), range(19, 26)))
    menus = records(v, forbidden(v, e))
    first, m = rounded(v, menus, {i: set() for i in v})
    second, n = rounded(v, menus, first)
    assert all(not first[i] & second[i] and i not in first[i] | second[i] for i in v)
    return m, n


if __name__ == "__main__":
    print("Interactions, returns, adjacent neighbourhood returns:", check_interactions())
    print("Rounding moves in two passes:", check_rounding())
