"""Check actual installed supports and returns. No Ramsey search."""
from itertools import combinations
from random import Random

from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from marked_vertex_returns import safe
from mixed_contact_trees import passes
from return_joins import induced


def marks(g):
    return sum(bool(g[x] & g[y]) for x in g for y in g[x] if x < y)


def install(g, P, Z, rng):
    R = set().union(*(g[x] for x in P))
    L = {x for x in R if g[x] & R}
    assert safe(conflicts(g), R) and Z <= L
    assert all(g[x] & g[y] for x in P for y in g[x] & L)
    rows = {z: (R-Z) | {z} for z in Z}
    count = 0
    for x, y in combinations(sorted(Z), 2):
        if y in g[x] and g[x] & g[y] & P:
            if rng.randrange(2):
                x, y = y, x
            rows[x].add(y)
            count += 1
    h = induced(g, set(g)-P)
    owner = dict(zip(sorted(P), sorted(Z)))
    for i, z in owner.items():
        h[i] = set()
        for v in rows[z]:
            edge(h, i, v)
    cost = sum(bool(g[v] & row) for row in rows.values() for v in row)
    assert cost <= len(P)*(len(L)-len(P)+1)+count
    old = sum(bool(g[i] & g[v]) for i in P for v in g[i])
    assert marks(h)-marks(g) <= cost-old
    return h, rows, owner, count


def small():
    rng = Random(151)
    tests = active = oriented = 0
    for _ in range(80):
        P = set(range(rng.choice([2, 3])))
        W = set(range(len(P), 9))
        g = graph(9, [])
        for x, y in combinations(sorted(W), 2):
            if not g[x] & g[y] and rng.random() < .47:
                edge(g, x, y)
        L = {x for x in W if g[x]}
        if len(L) < len(P):
            continue
        for x in W:
            edge(g, 0, x)
        for i in sorted(P-{0}):
            x = rng.choice(sorted(L))
            A = {x, min(g[x] & W)} | {v for v in W if rng.random() < .6}
            for v in A:
                if v not in L or g[v] & A:
                    edge(g, i, v)
        F = conflicts(g)
        for Z in combinations(sorted(L), len(P)):
            Z = set(Z)
            h, rows, owner, count = install(g, P, Z, rng)
            oriented += count
            H = conflicts(h)
            for S in subs(h):
                if not safe(H, S):
                    continue
                T = S-P
                assert safe(F, T)
                J = {owner[i] for i in S & P}
                assert all(passes(g, rows[z], T) for z in J)
                tests += 1
                if J:
                    U = (T-(Z-J)) | P
                    assert len(U) >= len(S) and safe(F, U)
                    active += 1
    assert oriented and active
    return tests, active, oriented


def cycles():
    for p in [5, 7, 9, 13]:
        m = (p-1)//2
        W = set(range(5*p))
        Z = set(range(p))
        P = set(range(5*p, 6*p))
        g = graph(6*p, [])
        for x in W:
            for j in Z:
                edge(g, x, ((x//p+1) % 5)*p+j)
        for i in P:
            for v in (W-Z) | {(i+j) % p for j in range(m)}:
                edge(g, i, v)
        for U in subs(P)[1:]:
            u = len(U)
            q = len(set().union(*(g[i] & Z for i in U)))
            assert q >= u and u*(q-m) >= u*(u-1)//2
        h, _, _, count = install(g, P, Z, Random(151))
        assert not count and marks(g)-marks(h) == p*(m-1)
        assert all(safe(conflicts(a), W) for a in [g, h])
        assert all(h[i] >= W-Z for i in P)
        yield p, marks(g)-marks(h)


if __name__ == "__main__":
    print("safe selections, active returns, oriented edges", small())
    print("labels and saved marks", list(cycles()))
