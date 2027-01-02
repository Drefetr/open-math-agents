"""Local checks for SupportPrice, using intrinsic rank in every host."""
from fractions import Fraction as F
from itertools import combinations
from shared_diamond_payments import forbidden, safe, sets, top


def supports(v, e):
    return {p: {x for x in v-p if all({x, y} in e for y in p)}
            for p in e if p <= v}


def book(rows):
    base = set(range(2*len(rows)))
    v = base.union(*rows)
    assert not base & set().union(*rows)
    e = set()
    for i, tips in enumerate(rows):
        pair = {2*i, 2*i+1}
        e.add(frozenset(pair))
        e.update(frozenset((a, z)) for a in pair for z in tips)
    return v, e, base


def prices(v, e):
    data = {}
    for z in sets(v):
        h = v-z
        rank = len(next(iter(top(h, forbidden(h, e)))))
        twice = sum(len(row) >= 2 for row in supports(h, e).values())
        data[frozenset(z)] = rank, twice
    return data


def optimize(v, e, lam, mu, r):
    data = prices(v, e)
    c, m = data[frozenset()]

    def score(z):
        a, b = data[z]
        return lam*min(c-a, r)+mu*(m-b)-len(z)

    z = max(data, key=lambda s: (score(s), -len(s)))
    a, b = data[z]
    for w in sets(v-z):
        u, t = data[z | w]
        change = lam*min(a-u, max(0, r-c+a))+mu*(b-t)-len(w)
        assert change == score(z | w)-score(z) <= 0
    return data, z


def price_control():
    v = set(range(6))
    e = {frozenset((x, y)) for x, y in combinations(v, 2) if x//2 != y//2}
    lam, mu = F(3, 2), F(1, 10)
    data, z = optimize(v, e, lam, mu, 1)
    assert data[frozenset()] == (4, 12)
    for w, (rank, count) in data.items():
        assert lam*min(4-rank, 1) <= len(w)
        assert mu*(12-count) <= len(w)
    assert data[frozenset((0, 2))] == (3, 1)
    assert lam+mu*11 > 2 and len(z) == 2
    # Full depth, nonuniform support counts.
    v, e, _ = book([{6, 7}, {6, 7, 8}, {7}])
    optimize(v, e, F(5, 4), F(1, 4), len(v))


def joint_payment():
    # Independent labels 5,6 pay different tips of a three-tip edge.
    v, e, base = book([{2, 3, 4}])
    v |= {5, 6}
    bills = {5: {5, 2}, 6: {6, 3}}
    fs = forbidden(v, e)
    probs = {5: F(4, 5), 6: F(3, 4)}
    joint = sum(probs.values())-1
    assert all(len(supports(v-w, e)[frozenset(base)]) == 2 for w in bills.values())
    # All couplings in this two-label case, by the two extreme joint masses.
    for both in (joint, min(probs.values())):
        mass = 0
        for chosen in sets(bills):
            p = (both if len(chosen) == 2 else probs[next(iter(chosen))]-both
                 if chosen else 1-sum(probs.values())+both)
            assert p >= 0
            h = v-set().union(*(bills[x] for x in chosen))
            if len(supports(h, e)[frozenset(base)]) < 2:
                mass += p
            local = forbidden(h, e)
            for t in sets(h):
                if safe(t, local):
                    assert safe(t | chosen, fs)
        assert mass >= joint > 0


def assignment():
    v, e, t = book([{10, 11}, {10, 12}, {10, 12}, {13, 14}, {11, 13}])
    tips = supports(v, e)
    assert safe(t, forbidden(v, e))
    # Saturate 10 on the first record. Label 12 now loses two choices.
    occupied = {10}
    lost = [p for p, row in tips.items() if p <= t and row-occupied == {12}]
    after = supports(v-occupied, e)
    assert len(lost) == 2 and all(len(after[p]) == 1 for p in lost)
    # A saturated label can fail without any unique outside label.
    assert tips[frozenset({0, 1})] <= {10, 11}
    records = {11: {0, 1, 10, 11}, 13: {6, 7, 13, 14}}
    assert not records[11] & records[13]
    # Disjoint records alone need not preserve unassigned edges.
    assert not safe(t, forbidden(v-{11, 13}, e))
    guard = set()
    for pair, row in tips.items():
        if pair <= t:
            guard.add(frozenset(sorted(row)[:2]))
    for chosen in sets(v-t):
        if not any(g <= chosen for g in guard):
            assert safe(t, forbidden(v-chosen, e))


def probe():
    v, e, _ = book([{8}, {9}, {8, 10}, {10}])
    q = {8, 9, 10}
    tips = supports(v, e)
    new = forbidden(v-q, e)
    for t in sets(v-q):
        sole = set().union(*(row for p, row in tips.items() if p <= t and len(row) == 1))
        if sole:
            assert sole & q and not safe(t, new)
        if safe(t, new):
            assert safe(t, forbidden(v, e))


if __name__ == "__main__":
    price_control()
    joint_payment()
    assignment()
    probe()
    print("SupportPrice passed: joint and full-depth prices, bills, saturation, guards, probe")
