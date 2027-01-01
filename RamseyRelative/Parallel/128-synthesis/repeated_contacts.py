"""Finite controls for repeated contacts, with no host enumeration."""
from itertools import combinations
from protected_payment import host, edge, safe, subsets
from spine_refunds import graph


def valid(g, pairs):
    lookup = {a: a for a in set().union(*g)}
    for a, b in pairs:
        lookup[b] = a
    q = {edge(lookup[a], lookup[b]) for a, b in g}
    if len(q) < len(g) or any(len(e) != 2 for e in q):
        return False
    if any(all(edge(a, b) in q for a, b in combinations(t, 2))
           for t in combinations(set(lookup.values()), 4)):
        return False
    qc = host(q)
    return all(frozenset(lookup[a] for a in f) in qc for f in host(g))


def copies(d):
    points = set().union(*d)
    g = {edge((i, a), (i, b)) for i in range(2) for a, b in d}
    for x in subsets(points):
        pairs = [((0, a), (1, a)) for a in x]
        assert valid(g, pairs) == safe(d, x)


def ordered(n):
    pairs = [(f"x{i}", f"y{i}") for i in range(n)]
    g = set()
    for i, j in combinations(range(n), 2):
        g |= graph((pairs[i][0], pairs[j][1], f"t{i}.{j}"))
    assert all(valid(g, [p]) for p in pairs)
    assert not valid(g, pairs[1:3])
    seen = set()
    for i, j in combinations(range(n), 2):
        x, y = pairs[i][0], pairs[j][1]
        tips = {a for a in set().union(*g) if edge(x, a) in g and edge(y, a) in g}
        assert tips and not tips & seen
        seen |= tips
    # A single tip for two edges with the same start breaks the middle merger.
    g.add(edge("t0.2", "y1"))
    assert not valid(g, [pairs[1]])


def rectangle():
    # A bounded colour degree array. Some colours name actual columns.
    from fractions import Fraction
    from itertools import permutations
    n, b, t = 48, 2, 2
    def colour(i, j):
        return n + ((i//2 + j//2) % (n//2))

    rows = max(permutations(range(n), t),
               key=lambda r: len({colour(i, 0) for i in r}))
    # Here all colours are in the opposite shore. Count only columns
    # avoiding themselves as a colour, as in the loopless graph test.
    def tip(i, j):
        a = colour(i, j)
        return a if a != n+j else 3*n+i*n+j

    family = [{n+j} | {tip(i, j) for i in rows} for j in range(n)]
    assert all(len(f) == t+1 for f in family)
    assert max(sum(a in f for f in family) for a in set().union(*family)) <= 1+t*b
    used = set()
    for f in family:
        if used.isdisjoint(f):
            used.update(f)
    lower = 2*n * Fraction(n-(t-1)*b, 2*n)**t
    assert len(used)//(t+1) >= (lower-t*t*b)/((t+1)*(1+t*b))


if __name__ == "__main__":
    rectangle()
    copies(graph("abc"))
    copies({edge(i, (i+1) % 5) for i in range(5)})
    ordered(6)
    print("Repeated contacts: double covers, simultaneous packing and distinct tips passed")
