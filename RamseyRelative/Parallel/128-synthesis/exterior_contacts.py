"""Finite cut, bin and scale checks for ExteriorContacts.md."""
from itertools import combinations, product
from fractions import Fraction
from cut_rewiring import conflicts, edge, powers


def check(s, o, graph):
    bad = conflicts(s | o, graph)
    ok = lambda vertices: not any(t <= vertices for t in bad)
    assert ok(s)
    assert all(len(t & s) == 2 and len(t & o) == 1
               for t in bad if t & s and t & o)
    nbr = {x: {i for i in s if edge(i, x) in graph} for x in o}
    links = {x: {t-{x} for t in bad if x in t and t-{x} <= s} for x in o}
    contacts = {x: len(set().union(*links[x])) for x in o}
    for x, y in combinations(o, 2):
        assert edge(x, y) not in graph or not nbr[x] & nbr[y]
    subsets = powers(s)
    def alpha(points):
        edges = set().union(*(links[x] for x in points))
        return max(len(a) for a in subsets if all(not e <= a for e in edges))
    tests = 0
    for t in powers(o):
        if not ok(t):
            continue
        edges = set().union(*(links[x] for x in t))
        for a in subsets:
            assert ok(t | a) == all(not e <= a for e in edges)
            tests += 1
        d = len(s)-len(t)
        assert alpha(t) <= d
        for z in [1, 2, 4, 8, 16]:
            light = {x for x in t if contacts[x] < z}
            assert alpha(light) <= d+len(t-light)
            assert 2*len(set().union(*(links[x] for x in light))) <= sum(
                contacts[x]**2 for x in light)
    # Choose one actual cover per point, with private padding.
    covers = {x: next(a for a in subsets if a <= nbr[x] and
                      all(a & e for e in links[x])) for x in o}
    b = max(map(len, covers.values()))+1
    count = len(s)
    for x in o:
        extra = b-len(covers[x])
        covers[x] = covers[x] | set(range(count, count+extra))
        count += extra
    r = 2
    hits = {e: 0 for e in graph if e <= o}
    for colors in product(range(r), repeat=count):
        for j in range(r):
            group = {x for x in o if all(colors[i] == j for i in covers[x])}
            base = {i for i in s if colors[i] != j}
            for e in hits:
                hits[e] += int(e <= group)
            for a in powers(group):
                if all(not e <= a for e in graph):
                    assert ok(base | a)
    assert hits and all(h*r**(2*b-1) == r**count for h in hits.values())
    return tests, r**count


def cycle(m):
    # Base is a matching. Each outsider tips two of its edges.
    s, o = set(range(2*m)), set(range(2*m, 3*m))
    g = {edge(2*i, 2*i+1) for i in range(m)}
    for i in range(m):
        for j in (i, (i+1) % m):
            g.update(edge(2*m+i, 2*j+k) for k in range(2))
    for x, y in combinations(o, 2):
        if (y-x) not in (1, m-1):
            g.add(edge(x, y))
    return check(s, o, g)


if __name__ == '__main__':
    for m in (4, 5):
        print("Cut tests, colourings:", cycle(m))
    for a in range(513):
        bill = sum(z if z <= a else Fraction(a*a, z)
                   for z in (2**j for j in range(15)))
        assert bill <= 4*a
    print("Dyadic accounting passed")
