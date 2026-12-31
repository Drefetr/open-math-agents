"""Lightweight controls for the contact budget. No extremal graph search."""
from itertools import combinations, product
from math import isqrt


def subsets(items, size=None):
    for k in range(len(items)+1) if size is None else [size]:
        for row in combinations(items, k):
            yield frozenset(row)


def edge(i, j):
    return frozenset((i, j))


def price(parts, c, m):
    best = [0]*(c+1)
    for order in parts:
        best = [min(best[s-i]+max(0, order-m[i]) for i in range(s+1))
                for s in range(c+1)]
    return best[c]


def contacts():
    # Two pentagons and cyclic unions of matchings. Each output adds one.
    m = (0, 2, 5)
    vertices = set(range(10))
    base = {edge(x+i, x+(i+1)%5) for i in range(5) for x in (0, 5)}
    r = price([5, 5], 2, m)
    assert r == 5 and price([4, 4], 2, m) > 8-5
    for count in range(1, 6):
        menu = {edge(i, 5+(i+j)%5) for i in range(5) for j in range(count)}
        common = [s for s in subsets(vertices, 3) if not any(e <= s for e in menu | base)]
        tau = min(len(y) for y in subsets(vertices) if all(y & s for s in common))
        if count == 1:
            assert tau >= 3
        for z in subsets(vertices):
            live = [e for e in menu if not e & z]
            delta = max(sum(v in e for e in live) for v in vertices)
            assert tau+len(z)+min(2*delta, (isqrt(1+16*len(live))-1)//2) >= r
        for k in range(1, 6):
            assert 5*min(k, count) >= sum(max(0, r-tau-2*i) for i in range(k))


def partitions():
    # A triangle and a separate bare edge have rank three.
    v = set(range(5))
    conflicts = [frozenset((0, 1, 2)), edge(3, 4)]
    c, m = 3, (0, 2, 5, 8)
    for parts in ((0, 1, 2, 3, 4), (0, 0, 1, 2, 3), (2, 1, 1, 3, 0)):
        r = price([parts.count(i) for i in set(parts)], c, m)
        assert r > 0
        choices = [[(a, b) if parts[a] < parts[b] else (b, a)
                    for a, b in combinations(f, 2) if parts[a] != parts[b]]
                   for f in conflicts]
        for picked in product(*(row for row in choices if row)):
            for z in subsets(v):
                deg = [sum(a == i and b not in z for a, b in set(picked)) for i in v-z]
                for q in range(4):
                    assert sum(x > q for x in deg) >= r-len(z)-q*c


def allocation():
    # Construct single-label links with disjoint exterior pairs, plus
    # two-label triangles. Every pair of labels has a large hitting price.
    labels = range(6)
    offers = [({i}, {100*i+2*k+10, 100*i+2*k+11}, i)
              for i in labels for k in range(24)]
    offers += [({i, j}, {1000+100*i+10*j+k}, i)
               for i, j in combinations(labels, 2) for k in range(5)]
    for order in [offers, offers[::-1]]:
        for veto in [set(), {10, 11, 12, 110}]:
            load = [0]*6
            used = veto.copy()
            while load.count(4) < 5:
                least = set(sorted((i for i in labels if load[i] < 4),
                                   key=lambda i: load[i])[:2])
                a, x, owner = next(row for row in order if row[0] <= least and not row[1] & used)
                assert owner in a and not x & used
                load[owner] += 1
                used.update(x)


def parallel_lists():
    # Synthetic two-point offers. Adjacent lists overlap on exterior
    # points but global load is at most two. Check repeated extraction.
    u = 2
    lists = [[{(i, k), ((i+1) % 5, k)} for k in range(8*u)] for i in range(5)]
    assert max(sum(v in o for row in lists for o in row)
               for v in set().union(*sum(lists, []))) == u
    def assign(i, used):
        if i == len(lists):
            return []
        for offer in lists[i]:
            if not offer & used:
                suffix = assign(i+1, used | offer)
                if suffix is not None:
                    return [offer]+suffix
        return None
    for _ in range(4*u):
        choices = assign(0, set())
        assert len(set().union(*choices)) == 2*len(lists)
        for row, selected in zip(lists, choices):
            row.remove(selected)


if __name__ == "__main__":
    parallel_lists()
    contacts()
    partitions()
    allocation()
    print("OK: common excesses, price, matching flow bounds, projections and allocation")
