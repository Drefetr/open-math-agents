"""Finite checks of SurvivorCube, standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from record_splits import conflicts, e, safe, subsets


def hidden():
    # Exact small sampling law. This tests the conditional calculation,
    # independently of the asymptotic lower bound on bt.
    w = [Q(x, 100) for x in (35, 17, 14, 12, 10, 7, 5)]
    b = 6
    v = set(range(len(w)))
    heavy = {i for i in v if b*w[i] >= 2}
    light = sorted(v-heavy)
    p = {i: b*w[i]/2 for i in light}
    law = {}
    for bits in product(range(3), repeat=len(light)):
        red = frozenset(i for i, z in zip(light, bits) if z == 1)
        blue = {i for i, z in zip(light, bits) if z == 2}
        prob = prod((1-p[i], p[i]/2, p[i]/2)[z] for i, z in zip(light, bits))
        law.setdefault(red, []).append((blue, prob))
    assert sum(a for row in law.values() for _, a in row) == 1
    assert sum(len(red | heavy)*a for red, row in law.items()
               for _, a in row) <= Q(b, 2)
    for red, row in law.items():
        rem = sorted(v-red-heavy)
        # A deterministic response can depend on the visible deletion.
        response = rem[(len(red) % 2)::2]
        mass = sum(a for _, a in row)
        for blue, a in row:
            assert a/mass == prod((p[i] if i in blue else 2-2*p[i])/(2-p[i])
                                   for i in rem)
        hits = sum(len(blue.intersection(response))*a for blue, a in row)
        assert hits/mass >= sum(w[i]*b/4 for i in response)
    for h in range(1, 8):
        for k in range(1, h+1):
            assert sum(sum(bits) < k for bits in product((0, 1), repeat=h)) == sum(
                comb(h, j) for j in range(k))
    print("conditional colour laws", len(law))


def cube():
    # Seven disjoint K(2,2,2) blocks. Nonzero binary linear forms
    # on three bits provide the seven separated trace coordinates.
    v = set(range(42))
    g = {e(6*i+a, 6*i+b) for i in range(7) for a, b in combinations(range(6), 2)
         if a//2 != b//2}
    bad = conflicts(v, g)
    sample = {6*i for i in range(7)}
    labels = {0, 6, 18}
    states = {}
    for a in range(8):
        s, deleted = set(), set()
        for i in range(7):
            bit = bin((i+1) & a).count("1") % 2
            omitted = 6*i+2*bit
            deleted.add(omitted)
            s.update(set(range(6*i, 6*i+6))-{omitted, omitted+1})
        assert len(s) == 28 and safe(s, bad)
        assert safe(s, conflicts(v-deleted, g))
        # Removing the other omitted tip in one block creates bare edges.
        assert not safe(s, conflicts(v-deleted-{min(deleted)+1}, g))
        assert all(not safe(s | {x}, bad) for x in v-s)
        states[frozenset(s & labels)] = s
    assert set(states) == set(subsets(labels))
    assert all(len((s ^ t) & sample) > len(labels)
               for s, t in combinations(states.values(), 2))
    bills = 0
    for a, s in states.items():
        remaining = s | labels
        records = []
        for triangle in bad:
            if triangle <= remaining:
                records.append(triangle)
                remaining -= triangle
        assert 3*len(records) >= len(labels-a)
        for tri in records:
            assert tri & (labels-s) and tri & (s-labels)
        if not a:
            assert len(records) == len(labels)
            for j in subsets(set(range(len(records)))):
                pattern = labels.intersection(set().union(*(records[i] for i in j)))
                state = states[frozenset(pattern)]
                for i in j:
                    assert (records[i] & s)-state
                    bills += 1
    print("separated patterns, forced omissions", len(states), bills)


def volume(n, d):
    return sum(comb(n, i) for i in range(d+1))


if __name__ == "__main__":
    hidden()
    cube()
    # Arithmetic only. No enumeration of graphs at these sizes.
    b, k = 16384, 5
    m, h = b//512, b//16
    assert 2**h > 8*k*volume(h, k-1)*volume(4*b, m)**2
    print("finite volume inequality passed")
