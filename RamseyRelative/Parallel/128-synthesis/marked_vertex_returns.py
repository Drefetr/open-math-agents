"""Finite controls for MarkedVertexReturns. No Ramsey search."""
from itertools import combinations
from random import Random

from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from mixed_contact_trees import passes
from remote_tips import triangles
from return_joins import induced


def safe(F, S):
    return not any(e <= S for e in F)


def marked(g):
    return set().union(*triangles(g))


def blocker_checks():
    rng = Random(151)
    tests = ties = 0
    P = {0, 1, 2}
    for _ in range(100):
        g = graph(8, [])
        for x, y in combinations(g, 2):
            common = g[x] & g[y]
            if y not in P and rng.random() < .51 and not any(g[z] & common for z in common):
                edge(g, x, y)
        F = conflicts(g)
        tops = [T for T in subs(g) if safe(F, T)]
        C = len(tops[-1])
        for T in tops:
            if len(T) != C or T & P:
                continue
            for U in subs(P)[1:]:
                B = {v for x in U for v in g[x] if not g[v] & g[x]}
                pairs = {frozenset((v, w)) for x in U for v in g[x]
                         for w in g[v] & g[x]}
                choices = [D for D in subs(T) if B & T <= D and safe(pairs, T-D)]
                price = len(choices[0])
                assert price >= len(U)
                assert all(safe(F, (T-D) | U) for D in choices)
                tests += 1
                ties += price == len(U)
    assert 0 < ties < tests
    return tests, ties


def module():
    g = graph(1, [])
    x, y, z, v, leaf, b = [add(g) for _ in range(6)]
    P = {x, y, z}
    for i in P | {b}:
        edge(g, 0, i)
    for i, j in [(x, y), (y, z), (z, leaf)]:
        edge(g, i, j)
    rims = []
    for i in (x, y):
        rim = [v]+[add(g) for _ in range(4)]
        rims.append(rim)
        for u, w in zip(rim, rim[1:]+rim[:1]):
            edge(g, i, u)
            edge(g, u, w)
            s = add(g)
            edge(g, s, u)
            edge(g, s, w)
        # Even granting all internal isolates their full exclusion power.
        for R in subs(rim):
            if not passes(g, R, {v}):
                assert any(passes(g, R, {u, w}) for u, w in zip(rim, rim[1:]+rim[:1]))
    W = set(g)-P-{0}
    full = set.union(*map(set, rims)) | {leaf}
    guard = {v, leaf}
    rows = [full, full, guard]
    out = induced(g, W)
    out[0] = set()
    edge(out, 0, b)
    for i, R in zip((x, y, z), rows):
        out[i] = set()
        edge(out, 0, i)
        for a in R:
            edge(out, i, a)
    F, Fout = conflicts(g), conflicts(out)
    assert len(out) == len(g)
    assert marked(out) < marked(g) and 0 not in marked(out)
    assert all(e in F for e in Fout if e <= W)
    assert all(e in Fout for e in F if e <= W)
    # The omitted private supports have no contacts to labels or sites.
    count = 0
    for T in subs(full | {b}):
        assert safe(F, T)
        a = passes(g, full, T)
        c = passes(g, guard, T)
        sites = ({x, y} if a else set()) | ({z} if c else set())
        assert safe(Fout, T | sites)
        returned = set(P) if a else ({z} if c else set())
        if v in T:
            returned.discard(x)
        assert len(returned) >= len(sites) and safe(F, T | returned)
        assert safe(Fout, T | {0}) == safe(F, T | {0})
        count += 1
    return count, len(marked(g)), len(marked(out))


if __name__ == "__main__":
    print("blocker tests and tight exchanges", blocker_checks())
    print("traces, original and output marked vertices", module())
