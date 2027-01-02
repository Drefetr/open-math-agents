"""Exact checks for WeightedFans. Synthetic controls do not assume extremality."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from scheduled_triangles import pack


def moves(tris, v, x):
    # Capacities scaled by r so the two payments are x and 5x/6.
    y = 5*x/6
    for t in tris:
        if min(v[i] for i in t) >= x:
            yield (t,), x, 3
    for t, u in combinations(tris, 2):
        if t & u and min(v[i] for i in t | u) >= y and min(
                v[i] for i in t & u) >= 2*y:
            yield (t, u), y, 5


def shared_edge():
    x = F(6)
    tris = [frozenset((0, 1, j)) for j in (2, 3, 4)]
    v = dict(enumerate([10, 9, 5, 5, 5]))
    assert not list(moves(tris, v, x))
    v[1] += 1
    assert len(list(moves(tris, v, x))) == 3
    v[0] -= 1
    assert not list(moves(tris, v, x))


def stopping():
    # Actual LP packing. Use the best upper bounds on h supplied by
    # packing and the two half-law inequalities, testing their sufficiency.
    rng = Random(151)
    x, y = F(6), F(5)
    tested = positive = 0
    for _ in range(180):
        n = rng.randint(6, 16)
        r = rng.randint(2, n)
        v = {i: F(rng.choice([2, 4, 5, 5, 5, 6, 9, 10, 12, 21]))
             for i in range(n)}
        p = {i for i in v if v[i] >= x}
        a = {i for i in v if y <= v[i] < x}
        tris = [frozenset(t) for t in combinations(v, 3)
                if not set(t) <= p and rng.random() < 0.08]
        if next(moves(tris, v, x), None):
            continue
        mass, _ = pack(set(v), tris, v)
        w = sum(v.values())
        low = sum(v[i] for i in v if i not in p)
        u = sum(v[i] for i in a)
        h = min(sum(mass.values()), 2*x*r-low-x*len(p),
                2*y*r-low+u/3)
        tested += 1
        if h <= 0:
            continue
        positive += 1
        factor = h/sum(mass.values())
        good = {t: z*factor for t, z in mass.items()
                if len(t & p) == 2 and t & a}
        for i in p:
            assert sum(z for t, z in good.items() if i in t) <= 2*y
        e, z = w-3*h, low-h
        assert z >= 0 and e >= 0
        assert 6*h+z-5*x*r-e <= sum(good.values()) <= y*len(p)
        assert 20*x*r >= 23*h-3*e+11*z/2
    assert positive > 10
    return tested, positive


def repeated_fans():
    # Three disjoint complete tripartite blocks with equal weight per
    # shore. Omit a different shore in each block, using each size once.
    # These three responses all have size r and weight 2/3.
    parts = [[{(b, s, i) for i in range(n)} for s, n in enumerate((1, 1, 4))]
             for b in range(3)]
    w = {v: F(1, 9*len(p)) for block in parts for p in block for v in p}
    r = 12
    tris = [frozenset(t) for block in parts for t in product(*block)]
    for j in range(3):
        q = {v for v in w if (v[0]+j) % 3 != v[1]}
        assert len(q) == r and sum(w[v] for v in q) == F(2, 3)
        assert not any(t <= q for t in tris)
    x = F(3, 8)
    v = {i: r*z for i, z in w.items()}
    bill, mass, pins = 0, F(0), set()
    while (choice := next(moves(tris, v, x), None)):
        ts, price, cost = choice
        assert len(ts) == 2 and len(ts[0] & ts[1]) == 2
        for t in ts:
            for i in t:
                v[i] -= price
                assert v[i] >= 0
            pins.update(t)
            mass += price/r
        bill += cost
        assert 2*mass == 2*x*bill/(3*r)
        assert len(pins) < bill and sum(v.values()) == r*(1-3*mass)
        for j in range(3):
            value = sum(v[i] for i in v if (i[0]+j) % 3 != i[1])
            assert value/r == F(2, 3)-2*mass
    assert bill == 30 and len(pins) == 18


def constants():
    for r, b in product((1, 10, 197, 10007), (0, 4, 5, 57, 1034)):
        B = max(0, b-4)
        delta = F(46*B, 180*r+197*B)
        t = (2-delta)/3
        target = (23-64*delta)/69
        assert delta/2 == target*F(23*B, 60*r+23*B)
        m = F(0)
        total = 0
        for c in (3, 5, 5, 3, 3, 5):
            if m >= target:
                break
            h, e = 2*t-1-m, 2*delta
            assert h == 2*(t-2*m)-(1-3*m)
            assert e == 1-3*m-3*h
            x = (23*h-3*e)/20
            new = m+c*x/(3*r)
            assert target-new == (target-m)*(1-F(23*c, 60*r))
            total += c
            assert new >= target*F(23*total, 60*r+23*total)
            m = new


if __name__ == "__main__":
    shared_edge()
    repeated_fans()
    constants()
    print("WeightedFans passed, stalled / positive h:", stopping())
