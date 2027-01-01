"""Local checks of HeavyWiring. No Ramsey search."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from random import Random
from contact_tables import edge, add, rank, triangle_free
from exterior_rows import conflicts, subs


def graph(n, edges):
    g = {v: set() for v in range(n)}
    for a, b in edges:
        edge(g, a, b)
    return g


def square(g):
    return {x: (g[x] | set().union(*(g[y] for y in g[x])))-{x} for x in g}


def delta(g):
    return max(map(len, g.values()))


def check_placement(Q, size, F, J):
    assert triangle_free(Q)
    Q2 = square(Q)
    d, e = delta(Q), delta(Q2)
    R = len(Q)-1-2*(d*delta(graph(size, F))+e*delta(graph(size, J)))
    assert R > 0
    count = 0
    hits = Counter()
    for pos in permutations(Q, size):
        if any(pos[y] in Q[pos[x]] for x, y in F):
            continue
        if any(pos[y] in Q2[pos[x]] for x, y in J):
            continue
        count += 1
        for x, y in combinations(range(size), 2):
            for j, rule in enumerate((Q, Q2)):
                hits[x, y, j] += pos[y] in rule[pos[x]]
    assert count
    for (x, y, j), val in hits.items():
        assert val*R <= count*(d, e)[j]
    return count


def bill(rng, Q):
    B = set(range(4))
    h = graph(7, [])
    for x, y in combinations(h, 2):
        common = h[x] & h[y]
        if rng.random() < .49 and not any(h[z] & common for z in common):
            edge(h, x, y)
    q2 = square(Q)
    R = len(Q)-1
    total = sum(min(Fraction(1), Fraction(
        delta(q2)*sum(x < y and x in B for y in h[x] & B)
        + delta(Q)*len(list(combinations(h[x] & B, 2))), R)) for x in h)
    costs = []
    for a in permutations(Q, len(B)):
        y = {x for x in B for z in h[x] & B if x < z and a[z] in q2[a[x]]}
        y |= {v for v in h for x, z in combinations(h[v] & B, 2) if a[z] in Q[a[x]]}
        costs.append(len(y))
        out = {v: h[v]-y for v in h if v not in y}
        new = [(x, z) for x, z in combinations(B-y, 2) if a[z] in Q[a[x]]]
        for x, z in new:
            assert z not in out[x]
            edge(out, x, z)
        assert all(not out[x] & out[z] for x, z in new)
    assert sum(costs) <= total*len(costs)
    return max(costs)


def physical(marked, shared, deletion):
    # Three owners, a private heavy point each. Only two are joined.
    # Optional old triangle in D plus a surviving external tip.
    X, B = set(range(3)), set(range(3, 6))
    h = graph(10, [(i, i+3) for i in X])
    D = set(range(6, 10))
    if marked:
        tip = add(h)
        for x in [6, 7]:
            edge(h, tip, x)
        edge(h, 6, 7)
    if deletion:
        u = add(h)
        for v in B:
            edge(h, u, v)
    old = conflicts(h)
    good = [s for s in subs(h) if not any(b <= s for b in old)]
    clear = [s for s in good if all(h[x] & D and not h[x] & s & D for x in s & D)]
    p, q = 3, 2
    c = max(max(map(len, good)), p+max(map(len, clear)))
    out = {x: h[x].copy() for x in h}
    if deletion:
        del out[u]
        for x in out:
            out[x].discard(u)
    edge(out, 3, 4)
    rows = [X]*2 if shared else [{x} for x in X]
    for row in rows+[set()]*(p+1-len(rows)):
        z = add(out)
        for v in row | D:
            edge(out, v, z)
    assert rank({v: out[v] & B for v in B}, B) == q
    bans = conflicts(out)
    assert max(len(s) for s in subs(out) if not any(a <= s for a in bans)) <= c


def separated_stars():
    # Four pentagons on twenty old points, pair owners across pentagons.
    Q = graph(20, [(i, i+1 if i % 5 != 4 else i-4) for i in range(20)])
    assert rank(Q, set(Q)) == 8
    H = graph(31, [])
    for z in range(20):
        edge(H, z, 20+z%10)
        edge(H, z, 30)
    assert all(30 in H[x] & H[y] for x, y in combinations(Q, 2))
    G = {v: H[v]-{30} for v in range(30)}
    for v in Q:
        G[v].update(Q[v])
    assert triangle_free(G)
    # After removing the common tip there is one point of net gain.
    assert 10-rank(Q, set(Q))-1 == 1


if __name__ == "__main__":
    cycle = graph(10, [(i, (i+1) % 10) for i in range(10)])
    matching = graph(9, [(0, 1), (2, 3), (4, 5), (6, 7)])
    print("Legal injections:", check_placement(cycle, 4, [(0, 1), (2, 3)], []),
          check_placement(matching, 5, [(0, 1)], [(1, 2), (3, 4)]))
    rng = Random(151)
    assert max(bill(rng, cycle) for _ in range(10)) >= 2
    for i in range(8):
        physical(i & 1, i & 2, i & 4)
    separated_stars()
    print("10 averaged bills, 8 physical comparisons and shared-tip wiring passed")
