"""Finite controls for BatchCompensation.md. All conflicts are frozen."""
from itertools import product
from cut_rewiring import edge, conflicts, powers, safe
from witness_bundles import assign


def paid_component(k, i):
    # Base x_1,...,x_k,z. The label i can switch to all y's at zero loss.
    z = i+1
    xs = set(range(i+2, i+2+k))
    ys = {x+k for x in xs}
    graph = {edge(i, x) for x in xs} | {edge(z, y) for y in ys}
    graph.update(edge(x, x+k) for x in xs)
    return xs | {z}, ys | {i}, graph


def check_local():
    # Two modules, plus a two-label mixed triangle through their starts.
    t0, u0, g0 = paid_component(3, 0)
    t1, u1, g1 = paid_component(3, 8)
    labels = {0, 8}
    t = t0 | t1
    v = t | u0 | u1
    g = g0 | g1 | {edge(2, 10), edge(10, 5)}
    bad = conflicts(v, g)
    assert {2, 10, 5} in bad and not any(f <= t for f in bad)
    lists = {0: {2, 3, 4}, 8: {10, 11, 12}}
    assert all(edge(i, x) in bad for i in labels for x in lists[i])
    options = safe(v, g)
    count = 0
    for veto in powers({1, 5, 9, 13}):
        valid = [s for s in options if not s & veto]
        for requested in powers(labels):
            def score(s):
                return len(s)+len(s & requested)
            opt = max(map(score, valid))
            for s in valid:
                if score(s) != opt:
                    continue
                for b in powers(s & requested):
                    starts = set().union(*(lists[i] for i in b))
                    domain = starts | (s-labels)
                    rows = [f for f in bad if f <= domain]
                    assert all(f & starts and f & (s-t-labels) for f in rows)
                    # Enumerate all minimal hitting choices, including empty.
                    for points in product(*rows):
                        w = set(points)
                        restored = ((s-b) | starts)-w
                        assert restored in valid
                        assert len(w) >= len(starts)-2*len(b)
                        assert score(restored) <= opt
                    count += 1
    assert count > 0
    print("Local subcollection comparisons:", count)


def active_but_wasteful():
    # Star with no payment and two balanced components. Optimize separately
    # on the components, since both feasibility and score factor.
    t0 = {1, 2, 3}
    t1, u1, g1 = paid_component(3, 4)
    t2, u2, g2 = paid_component(3, 12)
    labels = {0, 4, 12}
    components = [(t0 | {0}, {edge(0, x) for x in t0}),
                  (t1 | u1, g1), (t2 | u2, g2)]
    s = {0} | u1 | u2
    opts = [safe(v, g) for v, g in components]
    cap = sum(max(map(len, family)) for family in opts)
    assert all((s & v) in family for (v, _), family in zip(components, opts))
    assert cap-len(s) == 2 < len(s & labels)
    assert not any(f <= t0 | (s-labels) for v, g in components
                   for f in conflicts(v, g))
    assert len(t0 | u1 | u2)+2 > len(s)+3
    assert all(0 not in x for x in opts[0] if len(x)+int(0 in x) == 3)


def complete_records():
    # Multiple bases share all contacts. The same selection supports all
    # slots, and the matching must not reuse points on the second base.
    k, q, b = 82, 2, 2
    assert k-2 >= 20*q*b
    offers = {}
    for i in (0, 200):
        t, u, g = paid_component(k, i)
        assert len(t) == len(u) and all(not f <= t and not f <= u for f in g)
        # k+1 disjoint edges certify the common maximum.
        assert edge(i, i+2) in g and edge(i+1, i+2+k) in g
        records = [edge(x, x+k) for x in sorted(t-{i+1})]
        assert all(e in g for e in records)
        for j, a in product(range(q), range(b)):
            offers[i, j, a] = records
    chosen, _ = assign(offers, 2)
    assert chosen and len(set().union(*chosen.values())) == 2*len(chosen)


def stopping():
    for q, b, h, z in product(range(1, 4), range(1, 4), range(1, 5), range(1, 20)):
        k = 2*(20*q*b+h+1)
        damage = (10*q*b*z)//k
        paid = z+5*q*b*z+damage
        m = z+damage+paid//h
        assert z*((h+1)*(k+10*q*b)+5*q*b*k) >= h*m*k


if __name__ == "__main__":
    check_local()
    active_but_wasteful()
    complete_records()
    stopping()
    print("Activity control, whole records and stopping bills passed.")
