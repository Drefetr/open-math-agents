"""Support-sensitive checks of SharedDiamondPayments."""
from fractions import Fraction
from itertools import combinations
from random import Random


def sets(xs):
    for i in range(len(xs)+1):
        for s in combinations(sorted(xs), i):
            yield set(s)


def forbidden(v, edges):
    e = {frozenset(p) for p in edges if set(p) <= v}

    def clique(s):
        return all(frozenset(p) in e for p in combinations(s, 2))

    assert not any(clique(s) for s in combinations(v, 4))
    tri = {frozenset(s) for s in combinations(v, 3) if clique(s)}
    return tri | {p for p in e if not any(p <= t for t in tri)}


def safe(s, fs):
    return not any(f <= s for f in fs)


def top(v, fs):
    # Branch on one forbidden set. Memoize the surviving vertex set.
    cache = {}

    def visit(s):
        key = frozenset(s)
        if key not in cache:
            f = next((a for a in fs if a <= s), None)
            if not f:
                cache[key] = {key}
            else:
                opts = set().union(*(visit(s-{x}) for x in f))
                cap = max(map(len, opts))
                cache[key] = {a for a in opts if len(a) == cap}
        return cache[key]
    return visit(v)


def control(r):
    # The components are disjoint, so ranks add.
    v = set('abx')
    e = [('a', 'b'), ('a', 'x'), ('b', 'x')]
    p, tips = {'x'}, set()
    for i in range(r):
        z, g, f, u, w = [c+str(i) for c in 'zgfuw']
        v.update([z, g, f, u, w])
        p.add(g)
        tips.add(z)
        e.extend([('a', z), ('b', z), (z, g), (f, g), (z, f), (g, u), (g, w)])
    orig = forbidden(v, e)
    after = forbidden(v-p, e)
    t = v-p-tips
    assert top(v-p, after) == {frozenset(t)}
    assert len(t) == 2+3*r
    assert max(map(len, top(v, orig))) == len(t)+r
    assert max(map(len, top(v-p, orig))) == len(t)+r-1
    assert safe((t-{'a'}) | {'x'} | tips, orig)
    for z in tips:
        assert not safe((t-{'a'}) | {z}, after)


def joint():
    theta = Fraction(1, 4)
    offers = [{0, 1}, {1, 2}, {0, 2}]
    for veto in ([{3}, {0}, {1}], [{2}, {0}, {1}], [set()]*3):
        pivots = set(range(4))
        prob = sum(theta**len(s)*(1-theta)**(4-len(s)) for s in sets(pivots)
                   if all(s & a and not s & b for a, b in zip(offers, veto)))
        total = 0
        for i in sets({0, 1, 2}):
            denied = set.union(*veto) | set().union(*(offers[j] for j in i))
            total += (-1)**len(i)*(1-theta)**len(denied)
        assert prob == total
        assert not set.intersection(*offers)


def charge():
    rng = Random(151)
    for _ in range(50):
        records = [(set(rng.sample(range(9), r)), set(rng.sample(range(8), d)))
                   for r, d in [(1, 2), (1, 1), (3, 1)] for _ in range(5)]
        occupied, paid = set(), set()
        n = 0
        for z, t in records:
            if not (z & occupied or t & paid):
                occupied |= z
                paid |= t
                n += 1
        assert len(occupied) <= 3*n and len(paid) <= 2*n
        assert all(z & occupied or t & paid for z, t in records)


if __name__ == '__main__':
    for size in (2, 3, 4):
        control(size)
    joint()
    charge()
    print('SharedDiamondPayments checks passed')
