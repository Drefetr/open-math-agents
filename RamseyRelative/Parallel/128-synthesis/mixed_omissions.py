"""Local finite checks. Controls need not be maximum-order failures."""
from itertools import combinations, product
from random import Random
import numpy as np
from scipy.optimize import linprog
from shared_diamond_payments import forbidden, sets, safe


def cycle(tipped):
    u = set(range(5))
    v = u | ({5} if tipped else set())
    edges = {frozenset((i, (i+1) % 5)) for i in u}
    if tipped:
        edges.update([frozenset((0, 5)), frozenset((1, 5))])
    return u, v, edges


def schedule(tipped):
    u, v, edges = cycle(tipped)
    fs = forbidden(v, edges)
    cap = 2 + int(tipped)
    assert max(len(x) for x in sets(v) if safe(x, fs)) == cap
    replies = [x for x in sets(v) if len(x) == cap and safe(x, fs)]
    adj = {x: {y for y in v if {x, y} in edges} for x in v}
    marked = set().union(*(e for e in fs if len(e) == 3))
    # Requests measured in twelfths. The first pair can exceed one only
    # with the outside tip, even though both induced regions are cycles.
    q = [8, 6, 6, 6, 4] if tipped else [8, 4, 8, 4, 4]
    for e in edges:
        if e <= u:
            assert sum(q[x] for x in e) <= (12 if e in fs else 14)

    def serve(a, l):
        def options():
            for i in sets(a):
                n = a & set().union(*(adj[x] for x in i))
                if i & n:
                    continue
                w = a-i-n
                yield (2*sum(l[x] for x in i)+sum(l[x] for x in w), i, w)
        val, i, w = max(options(), key=lambda z: z[0])
        # Test the half-integral score independently, including all choices
        # of first response satisfying the actual row.
        row = i | w
        f_list = [f for f in replies if all(x not in f or
                  (adj[x] & row and not (adj[x] & row & f)) for x in row)]
        assert f_list
        for f in f_list:
            j = i | (f & w)
            extra = set(sorted(a-j, key=l.get, reverse=True)[:1])
            live = forbidden(v-(extra & marked), edges)
            s = next(x for x in replies if not x & (j | extra) and safe(x, live))
            score = sum(l[x]*((x not in f)+(x not in s)) for x in a)
            assert 12*score >= 2*sum(l[x]*q[x] for x in a)
        return f, s

    rng = Random(151)
    for a in sets(u):
        if safe(a, fs):
            for _ in range(6):
                serve(a, {x: rng.randint(1, 10) for x in u})
    lag = {x: 0 for x in u}
    for step in range(1, 101):
        a = {x for x in u if lag[x] > 0}
        assert safe(a, fs)
        f, s = serve(a, lag)
        for x in u:
            lag[x] += 2*q[x]-12*((x not in f)+(x not in s))
        assert sum(max(z, 0)**2 for z in lag.values()) <= 24**2*len(u)*step
    if not tipped:
        # Two-deletion survival and the strict bound with uniform marginals.
        assert all(any(not d & x for x in replies) for d in subsets2(u))
        assert all(sum(x in a for a in replies)/len(replies) <=
                   .5 - (.25*.2)/(2*(1+.2+.25)) for x in u)
    print('cycle schedule passed, outside tip:', tipped)


def subsets2(u):
    return map(set, combinations(u, 2))


def dual(u, v, edges, eps, weights):
    fs = forbidden(v, edges)
    triangles = [q for q in fs if len(q) == 3 and q <= u]
    cols = [e for e in edges if e <= u] + triangles
    a = np.array([[int(x in e) for x in sorted(u)] for e in cols])
    profits = np.array([2 if len(e) == 3 else
                        1 if e in fs or any(e <= t for t in triangles)
                        else 1-eps for e in cols])
    lp = linprog(weights, A_ub=-a, b_ub=-profits, bounds=(0, 1))
    packing = linprog(-profits, A_ub=a.T, b_ub=weights)
    assert lp.success and packing.success and abs(lp.fun+packing.fun) < 1e-9
    return lp.fun


def double_lists():
    # Accounting on actual sets in two disjoint triangles, without
    # assuming that this small graph has the extremal response property.
    u = set(range(6))
    triangles = [{0, 1, 2}, {3, 4, 5}]
    replies = [x for x in sets(u) if safe(x, triangles) and len(x) == 3]
    n = overlap = 0
    for y in sets(u):
        q = u-y
        if not safe(q, triangles):
            continue
        for f, g in product(replies, repeat=2):
            if q & f & g:
                continue
            y1, y2 = y-f, y-g
            if len(y1) > 1 or len(y2) > 2:
                continue
            assert len(y) >= len(f)+len(g)-6+len(y1)+len(y2)
            n += 1
            overlap += bool(y1 & y2)
    assert overlap
    print('Two-list comparisons and overlaps:', n, overlap)


if __name__ == '__main__':
    double_lists()
    for tip in (False, True):
        schedule(tip)
        u, v, e = cycle(tip)
        cost = dual(u, v, e, 1/6, [.5, .5, 0, 0, 0])
        assert abs(cost-(5/12 if tip else .5)) < 1e-9
    v = set(range(3))
    e = {frozenset(p) for p in combinations(v, 2)}
    # Tiny third weight makes an internal edge column essential.
    assert abs(dual(v, v, e, 1/6, [.49, .49, .02])-.51) < 1e-9
    print('Mixed edge/triangle dual passed.')
