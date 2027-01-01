"""Small checks for CombiningGroups.md. All witnesses are from a single host."""
from itertools import combinations, product
from random import Random

from seed_payment import conflicts, subsets


def safe(t, f):
    return not any(e <= t for e in f)


def payment(r, y, f):
    return next(d for d in subsets(r) if safe((r-d) | y, f))


def matching(edges):
    mate = {}

    def augment(x, seen):
        for u, y in edges:
            if u != x or y in seen:
                continue
            seen.add(y)
            if y not in mate or augment(mate[y], seen):
                mate[y] = x
                return True
        return False

    for x in sorted({x for x, _ in edges}):
        augment(x, set())
    return set(mate)


def combine(x, r, f, k, counts):
    prices = {y: payment(r, y, f) for y in subsets(x) if safe(y, f)}
    b = 1+max(len(y) for y, d in prices.items() if len(d) <= 2*k*len(y))
    groups, rest = [], x
    for y, d in prices.items():
        if y and y <= rest and len(d) <= k*len(y):
            groups.append(y)
            rest -= y
    if len(groups) < 2:
        return
    counts[0] += 1
    owners = {z: i for i, y in enumerate(groups) for z in y}
    mass = len(owners)
    projected = set()
    for clique in f:
        if clique <= r | owners.keys():
            pair = next(((u, v) for u, v in combinations(sorted(clique-r), 2)
                         if owners[u] != owners[v]), None)
            if pair:
                projected.add(pair)
    for keep in subsets(range(len(groups))):
        chosen = frozenset(z for z, i in owners.items() if i in keep)
        paid = frozenset().union(*(prices[groups[i]] for i in keep))
        losses = [(u, v) for u, v in projected if {u, v} <= chosen]
        survivors = chosen-{u for u, v in losses}
        assert safe((r-paid) | survivors, f)
        assert len(chosen)-2*len(losses) < b
    for num in range(1, 6):
        assert 5*num*mass <= 25*b+2*num*num*len(projected)


def test(v, edges, counts):
    f = conflicts(v, edges)
    sets = [s for s in subsets(v) if safe(s, f)]
    r = max(sets, key=len)
    cap = len(r)
    exterior = v-r
    combine(exterior, r, f, 1, counts)
    for k in range(2, min(4, cap-1)+1):
        for menu in subsets(exterior):
            if not menu or any(len(payment(r, y, f)) <= k*len(y)
                               for y in subsets(menu) if y and safe(y, f)):
                continue
            for h in range(1, k):
                active = [s for s in sets if len(s)+h*len(s & menu) > cap]
                if not active:
                    continue
                terminals = set()
                for s in active:
                    y = s & menu
                    counts[1] += 1
                    counts[2] += bool(s & r)
                    counts[6] += len(y) > 1
                    cliques = [e for e in f if e <= r | y]
                    for picks in product(*(e-s for e in cliques)):
                        p = frozenset(picks)
                        assert p <= r-s and len(p) > k*len(y)
                        assert safe((r-p) | y, f)
                        ordinary = s-(y | r)
                        options = [list(product(e & p, e & ordinary))
                                   for e in f if e <= p | (s-y)]
                        assert all(options)
                        demand = (k-1)*len(y)+1-cap+len(s)
                        for projection in product(*options):
                            counts[3] += 1
                            counts[4] += any(len(o) > 1 for o in options)
                            matched = matching(projection)
                            assert len(matched) >= demand
                            reserve = sorted(matched)[:demand]
                        terminals.update(reserve)
                u = (k-1-h)*min(len(s & menu) for s in active)+1
                assert len(terminals) > u
                for keep in combinations(terminals, u):
                    deleted = terminals-set(keep)
                    remaining = v-deleted
                    new_f = conflicts(remaining, edges)
                    assert all(len(s)+h*len(s & menu) <= cap
                               for s in subsets(remaining) if safe(s, new_f))
                    counts[5] += h*len(menu) > len(deleted)


def main():
    rng = Random(151)
    counts = [0]*7
    for _ in range(100):
        v = frozenset(range(8))
        edges = {frozenset(e) for e in combinations(v, 2) if rng.random() < .39}
        try:
            conflicts(v, edges)
        except AssertionError:
            continue
        test(v, edges, counts)
    # A label with five bare bank contacts, three alternative terminals,
    # and a common isolated vertex. One terminal can have two projected ends.
    for triangular in (False, True):
        edges = {frozenset((5, i)) for i in range(5)}
        edges.update(frozenset((6+i, i)) for i in range(3))
        if triangular:
            edges.update([frozenset((6, 7)), frozenset((0, 7))])
        test(frozenset(range(10)), edges, counts)
    # Two simultaneously active labels with disjoint three-point bills.
    edges = {frozenset((6+i//3, i)) for i in range(6)}
    edges.update(frozenset((8+i, j)) for i, j in enumerate([0, 1, 3, 4]))
    test(frozenset(range(12)), edges, counts)
    print("packings, active, overlapping, projections, flexible, gains, joint:", *counts)
    assert all(counts)


if __name__ == "__main__":
    main()
