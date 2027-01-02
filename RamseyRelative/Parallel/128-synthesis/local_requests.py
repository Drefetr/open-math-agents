"""Local template checks. No search over Ramsey orders."""
from itertools import combinations, product
from math import comb
from random import Random
from fractions import Fraction

from heavy_wiring import graph
from contact_tables import edge, add, subs
from hub_placement import install

from marked_vertex_returns import safe


def counts():
    # Exact joint failure bound for a complete family of transversals
    # (one choice in each of three parts), using all j-sets as upper bounds.
    r, m, t = 40, 26, 8
    N = r**3
    D = N-(r-1)**3
    total = direct = Fraction()
    for j in range(1, t+1):
        x = j-1
        inside = max(i*k*(x-i-k) for i in range(x+1) for k in range(x-i+1))
        direct += comb(m, j)*comb(3*r, x)*Fraction(x, 3*(r-t))**(3*j)
        total += comb(m, j)*comb(3*r, x)*Fraction(inside, N-t*D)**j
    assert 0 < total < 1
    assert 0 < direct < 1
    return float(total), float(direct)


def assignment(J, parts):
    rng = Random(151)
    menu = [set(A) for A in product(*parts)]
    for _ in range(100):
        f = {}
        for v in J:
            choices = [A for A in menu if A not in f.values()
                       and all(not A & f[w] for w in J[v] if w in f)]
            if not choices:
                break
            f[v] = rng.choice(choices)
        if len(f) == len(J):
            return f
    raise AssertionError("assignment missing")


def physical(marked):
    parts = [list(range(j, j+4)) for j in (0, 4, 8)]
    P = set(range(12))
    H = graph(12, [])
    for i in sorted(P):
        edge(H, i, add(H))
        if marked:
            x, y = add(H), add(H)
            edge(H, i, x)
            edge(H, i, y)
            edge(H, x, y)
    for part in parts:
        for i, j in combinations(part, 2):
            x, y = add(H), add(H)
            edge(H, i, x)
            edge(H, x, y)
            edge(H, y, j)
    J = graph(13, [(v, (v+d) % 13) for d in (1, 5) for v in range(13)])
    J = {-i-1: {-v-1 for v in row} for i, row in J.items()}
    inds = [U for U in subs(J) if all(not J[x] & U for x in U)]
    assert max(map(len, inds)) == 4
    f = assignment(J, parts)
    W = set(H)-P
    rows = {v: set().union(*(H[i] for i in f[v])) for v in J}
    edges = [(x, y) for x, y in combinations(J, 2) if x in J[y]]
    G = install({w: H[w] & W for w in W}, rows, edges)
    assert len(G) == len(H)+1

    # Direct forbidden sets using all common tips, including unselected sites.
    def forbidden(g):
        assert all(not (g[x] & g[y] & g[z]) for x in g for y in g[x]
                   for z in g[x] & g[y])
        return {frozenset([x, y]) for x in g for y in g[x] if not g[x] & g[y]} | {
            frozenset([x, y, z]) for x in g for y in g[x] for z in g[x] & g[y]}

    old, new = forbidden(H), forbidden(G)
    assert all(not G[x] & G[y] for x, y in edges)
    def legal(A):
        R = set().union(*(H[i] for i in A))
        return safe(old, R) and all(not H[x] & R for i in A for x in H[i]
                                    if not H[x] & H[i])
    assert sum(legal(A) for A in combinations(P, 3)) == 64
    assert not any(legal(A) for A in combinations(P, 4))
    # W consists of isolated points and pairs. After fixing the selected
    # sites, optimize the exterior exactly by independent components.
    components = {frozenset({x} | (H[x] & W)) for x in W}
    assert sum(map(len, components)) == len(W)
    assert all(any(e & W <= c for c in components) for e in new)
    C = 12+18+24*marked
    best = 0
    for U in inds:
        I = set().union(*(f[v] for v in U))
        assert len(I) >= len(U)
        size = len(U)
        for c in components:
            allowed = [T for T in subs(c) if safe(new, T | U)]
            assert all(safe(old, T | I) for T in allowed)
            size += max(map(len, allowed))
        best = max(best, size)
    assert best <= C
    return len(inds), C, best


if __name__ == "__main__":
    print("finite probability upper bound", counts())
    print("site selections, initial and final caps", physical(False), physical(True))
