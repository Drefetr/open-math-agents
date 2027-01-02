"""Local checks for SurvivorTraces. No control is claimed extremal."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from shared_diamond_payments import forbidden, safe, sets


def blocks(q):
    groups = [set(range(3*i, 3*i+3)) for i in range(q)]
    edges = {frozenset(e) for g in groups for e in combinations(g, 2)}
    return groups, set.union(*groups), edges


def mixed():
    groups, v, edges = blocks(3)
    fs = forbidden(v, edges)
    r, a = 4, 1
    first = [f for f in map(set, combinations(v, r)) if safe(f, fs)]
    assert all(any(e <= f for e in edges) for f in first)
    # One from each triangle, then one extra. Every second response
    # chooses four of the six remaining points, hence is safe.
    pairs = [(set(t) | {x}, set(t)) for t in product(*groups) for x in v-set(t)]
    lam = Q(r, 2*r+a)
    marginal = dict.fromkeys(v, Q(0))
    for f, paid in pairs:
        assert f in first and not any(e <= paid for e in edges)
        second = list(map(set, combinations(v-paid, r)))
        assert all(safe(h, fs) for h in second)
        for x in v:
            p = Q(sum(x in h for h in second), len(second))
            assert p <= Q(r, r+a)
            marginal[x] += (lam*(x in f) + (1-lam)*p)/len(pairs)
    beta = max(Q(sum(x in f-paid for f, paid in pairs), len(pairs)) for x in v)
    assert beta == Q(1, 9) and 2*r*beta < a
    assert set(marginal.values()) == {Q(4, 9)}
    assert max(marginal.values()) <= lam*(1+beta) < Q(1, 2)


def prices():
    groups, v, edges = blocks(4)
    fs = forbidden(v, edges)
    r, s = 6, 1
    # Uniform weights certify half. Symmetry gives the reverse bound.
    first = [f for f in map(set, combinations(v, r)) if safe(f, fs)]
    assert all(2*sum(x in f for f in first) == len(first) for x in v)
    for i in sets(v):
        if not any(e <= i for e in edges):
            for x in v-i:
                assert any(not (f & (i | {x})) for f in first)
    for f in first:
        for x in [set()] + [{u} for u in f]:
            j = f-x
            rhs = Q(s-len(x), 2*r)
            # A vertex of positive degree lies on an isolated edge.
            cost = sum(Q(1, 2*len(v)) for u in j
                       if any(u in e and e <= j for e in edges))
            assert cost >= rhs
    # Check the priority inequality on nonuniform weights too, using
    # the actual minimum response weight, which may be below half.
    rng = Random(151)
    for _ in range(100):
        w = {x: rng.randrange(1, 100) for x in v}
        t = min(sum(w[x] for x in f) for f in first)
        f = rng.choice(first)
        support = [g & f for g in groups if g & f]
        best = sum(max(w[x] for x in g) for g in support)
        assert Q(r+s, r)*t <= sum(w.values())-best


def physical():
    for s in (2, 3, 5):
        b = 2*s
        groups, v, edges = blocks(b+s-1)
        deleted = {min(g) for g in groups[:b]}
        old, new = forbidden(v, edges), forbidden(v-deleted, edges)
        assert len(old) == b+s-1
        assert len([e for e in new if len(e) == 3]) == s-1
        assert len([e for e in new if len(e) == 2]) == b
        # Costs add over blocks. A frozen supported pair may now be bare.
        total = 0
        for g in groups:
            local = g-deleted
            assert safe(local, old) == bool(g & deleted)
            assert not safe(local, new)
            total += max(int(len(f) == 2) for f in sets(local) if safe(f, new))
        assert total == s-1 < 2*(s-1)


if __name__ == "__main__":
    mixed()
    prices()
    physical()
    print("SurvivorTraces: mixture, half boundary, weights and physical tips passed")
