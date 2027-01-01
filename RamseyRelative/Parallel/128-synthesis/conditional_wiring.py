"""Small exact checks for ConditionalWiring. No Ramsey-number computation."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from contact_tables import add, edge, rank, subs, triangle_free


def conditional(rng):
    V = set(range(6))
    u = {x: F(rng.randrange(1, 6), 8) for x in V}
    bad = [frozenset(p) for k in (2, 3) for p in combinations(V, k)
           if rng.random() < .17]
    bad = [a for a in bad if not any(b < a for b in bad)]
    dist = {s: prod(u[v] if v in s else 1-u[v] for v in V)
            for s in subs(V) if not any(a <= s for a in bad)}
    base = sum(dist.values())
    for J in subs(V):
        actual = sum(w for s, w in dist.items() if not s & J)/base
        bound = prod((1-u[i] for i in J), start=F(1))
        for a in bad:
            if a & J:
                bound /= 1-prod(u[i] for i in a)
        assert actual <= bound
    return len(bad)


def transverse(lists, edges):
    return any(all(not e <= set(selection) for e in edges)
               for selection in product(*lists))


def physical(lists, available):
    t = len(lists)
    B = set().union(*lists)
    g = {i: set() for i in B}
    def extra(points):
        z = add(g)
        for v in points:
            edge(g, z, v)
        return z

    def switches(points):
        if len(points) > 1:
            a, b = points[::2], points[1::2]
            x, y = extra(a), extra(b)
            edge(g, x, y)
            switches(a)
            switches(b)

    X = []
    for row in lists:
        X.append(extra(row))
        switches(sorted(row))
    f = 1
    for x, y in combinations(B, 2):
        if any({x, y} <= row for row in lists) or {x, y} in available:
            continue
        tip = extra([x, y])
        extra([tip])
        f += 1
    D = {extra([v]) for v in B}
    for z in D:
        extra([z])
    tip = extra([0])
    extra([tip])
    D.update(extra([tip]) for _ in X)
    assert triangle_free(g)
    assert {frozenset([x, y]) for x, y in combinations(B, 2)
            if not g[x] & g[y]} == set(available)
    c = 2*len(B)+f+t
    assert rank(g, set(g)-D) == c-t and rank(g, set(g)) == c
    total = 0
    for Q in subs(available):
        h = {x: g[x].copy() for x in g}
        for x, y in Q:
            edge(h, x, y)
        if not triangle_free(h):
            continue
        best = max(len(I) for I in subs(range(t))
                   if transverse([lists[i] for i in I], Q))
        for i in range(2*t-best+1):
            z = add(h)
            for v in D | ({X[i]} if i < t else set()):
                edge(h, z, v)
            if i+1 >= 2*t-best:
                assert triangle_free(h)
                assert rank(h, set(h)) == c+(i == 2*t-best)
        total += 1
    return total


def restricted():
    # r=2 and K a pentagon. Every one-edge withdrawal enables a
    # transversal, so every proper subgraph passes on this block.
    lists = [{0, 1}, {2, 3}, {4, 5}]+[set(range(6+3*i, 9+3*i)) for i in range(5)]
    pairs = [(0, 2), (0, 4), (3, 5)]
    for i in range(5):
        pairs.append((1, 6+3*i))
        for j in [7, 8]:
            pairs.append((j+3*i, j+3*((i+1) % 5)))
    A = {frozenset(e) for e in pairs}
    g = {x: set() for x in set().union(*lists)}
    for x, y in pairs:
        edge(g, x, y)
    assert triangle_free(g)
    assert not transverse(lists, A)
    assert transverse(lists[1:], A)
    for e in A:
        assert transverse(lists, A-{e})
    owner = {x: i for i, row in enumerate(lists) for x in row}
    image = {frozenset((owner[x], owner[y])) for x, y in pairs}
    assert all(frozenset(e) in image for e in combinations(range(3), 2))
    assert all(frozenset((7+3*i, 7+3*((i+1) % 5))) in A for i in range(5))
    return len(A)


if __name__ == "__main__":
    rng = Random(151)
    assert sum(conditional(rng) for _ in range(32)) > 0
    print("2048 exact conditional bounds passed")
    count = physical([{0, 1}, {2, 3}], [frozenset(e) for e in product([0, 1], [2, 3])])
    count += physical([{0}, {1}, {2}], [frozenset(e) for e in combinations(range(3), 2)])
    print(count, "physical wirings at the predicted count and one above passed")
    print(restricted(), "single-edge withdrawals in the two-restriction control passed")
