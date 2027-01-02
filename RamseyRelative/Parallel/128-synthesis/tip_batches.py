"""Exact local checks for TipBatches, including unequal sizes and overlapping bills."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from shared_diamond_payments import forbidden, safe, sets


def check(v, e, groups, rates):
    fs = forbidden(v, e)
    tri = [f for f in fs if len(f) == 3]
    d = max(sum(x in edge for edge in e) for x in v)
    ids = set(range(len(groups)))
    piv, owner, bill = zip(*groups)
    for p, t, y in groups:
        assert p <= t <= y <= v and safe(p, fs)
        for f in fs:
            if p & f and (len(f) == 2 or len(p & f) >= 2):
                assert f <= y
            if p & f and len(f-y) == 2:
                assert all(g <= (f-y) | t for g in tri if f-y < g)

    def exclusive(i, others):
        return piv[i]-set().union(*(bill[j] for j in others))

    pay, omit = {}, {}
    for i, j in combinations(ids, 2):
        pay[i, j] = {x for x in v-bill[i]-bill[j]
                     for u in exclusive(i, [j]) for w in exclusive(j, [i])
                     if {x, u, w} in tri}
    for key in combinations(ids, 3):
        choices = [exclusive(i, set(key)-{i}) for i in key]
        hits = [a for a in product(*choices) if set(a) in tri]
        omit[key] = min(({(a[i], a[j]) for a in hits}
                         for i, j in combinations(range(3), 2)), key=len)

    def amounts(p):
        mass = sum(p[i]*len(piv[i]) for i in ids)
        cost = sum(p[i]*len(bill[i]) for i in ids)
        x = sum(p[i]*p[j]*len(a) for (i, j), a in pay.items())
        loss = sum(p[i]*p[j]*len(piv[i] & bill[j])
                   for i in ids for j in ids if i != j)
        loss += sum(prod(p[i] for i in k)*len(a) for k, a in omit.items())
        b, a = (max(sum(p[i] for i in ids if u in rows[i]) for u in v)
                for rows in (piv, owner))
        assert 2*x <= a*d*mass and 6*loss <= 6*b*cost+a*b*d*mass
        return mass, cost, x, loss

    # Check all active subfamilies, recomputing the actual intrinsic conflicts.
    for active in sets(ids):
        mass, cost, x, loss = amounts([int(i in active) for i in ids])
        deleted = set().union(*(bill[i] for i in active))
        kept = set().union(*(exclusive(i, active-{i}) for i in active))
        for key in combinations(sorted(active), 2):
            deleted.update(pay[key])
        for key in combinations(sorted(active), 3):
            kept.difference_update(u for u, w in omit[key])
        assert len(deleted) <= cost+x and len(kept) >= mass-loss
        assert kept <= deleted
        intrinsic = forbidden(v-deleted, e)
        # Any counterexample has one original conflict whose exterior is safe.
        for f in fs:
            if f <= kept | (v-deleted):
                assert not safe(f-kept, intrinsic)

    # Verify both random endpoints, using exact rational expectations.
    p = list(rates)
    start = amounts(p)[0]
    t = max((len(piv[i]) for i in ids if 0 < p[i] < 1), default=0)
    while True:
        frac = [i for i in ids if 0 < p[i] < 1]
        if len(frac) < 2:
            if frac:
                p[frac[0]] = 0
            break
        i, j = frac[:2]
        u, w = len(piv[i]), len(piv[j])
        left = min(u*p[i], w*(1-p[j]))
        right = min(u*(1-p[i]), w*p[j])
        ends = []
        for step in (-left, right):
            q = p.copy()
            q[i] += step/u
            q[j] -= step/w
            ends.append(q)
        for lo, hi, old in zip(*(amounts(q) for q in ends), amounts(p)):
            assert right*lo+left*hi <= (left+right)*old
        p = min(ends, key=lambda q: sum(amounts(q)[1:]))
        assert amounts(p)[0] == start
    assert amounts(p)[0] >= start-t
    return amounts(rates)


def main():
    # Each opposite private edge has two tips. There are also cross triangles.
    m = 6
    v = set(range(4*m+m//2))
    e, groups = set(), []

    def clique(vertices):
        e.update(frozenset(uv) for uv in combinations(vertices, 2))

    for i in range(m):
        group = {i, i+m}
        groups.append((group, group, group))
        for u in group:
            clique([u, 2*m+i, 3*m+i])
    for i in range(0, m, 3):
        clique([i, i+1, i+2])
    for i in range(0, m, 2):
        clique([m+i, m+i+1, 4*m+i//2])
    assert check(v, e, groups, [F(1)]*m) == (12, 12, 9, 2)
    # One tip bought separately, a repeated group, and an endpoint deletion.
    groups += [({0}, {0, m}, {0, m}), groups[1], ({2}, {2}, {2, 2*m+2})]
    check(v, e, groups, [F(i+1, 11) for i in range(len(groups))])
    print("TipBatches passed: returns, loads, unequal-size rounding, both interactions")


if __name__ == "__main__":
    main()
