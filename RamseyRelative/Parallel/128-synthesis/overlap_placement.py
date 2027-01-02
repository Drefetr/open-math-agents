"""Small placement and actual safe-rank checks, no Ramsey-number search."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from random import Random

from contact_tables import add, edge, triangle_free
from heavy_wiring import graph
from return_joins import induced


def counts():
    rng = Random(151)
    checks = 0
    for r in range(4, 8):
        for _ in range(5):
            rows = list(range(r))
            rng.shuffle(rows)
            F = graph(r, zip(rows[::2], rows[1::2]))
            q = rng.randrange(2, r+1)
            J = graph(r, [(i, i+1) for i in range(q-1)])
            B = 2*max(map(len, J.values()))*max(map(len, F.values()))
            if r <= B:
                continue
            valid = [p for p in permutations(range(r))
                     if all(p[i+1] not in F[p[i]] for i in range(q-1))]
            assert valid
            order = list(range(r))
            rng.shuffle(order)
            old = {(): len(valid)}
            for j in range(1, r-B+1):
                new = Counter(tuple(p[i] for i in order[:j]) for p in valid)
                for key, value in new.items():
                    assert value*(r-B-j+1) <= old[key[:-1]]
                    checks += 1
                old = new
    return checks


def reuse():
    # A path on five sites, only four possible labels. Compute the exact
    # sequential law and test every independent marginal against product.
    from fractions import Fraction
    J = graph(5, [(i, i+1) for i in range(4)])
    weights = [Fraction(v, 10) for v in (1, 2, 3, 4)]
    F = graph(4, [(0, 1)])
    closed = {i: F[i] | {i} for i in F}
    beta = max(sum(weights[j] for j in closed[i]) for i in F)
    eta = {v: 1-beta*sum(j < v for j in J[v]) for v in J}
    law = {(): Fraction(1)}
    for v in J:
        nxt = {}
        for p, prob in law.items():
            allowed = [i for i in F if all(p[j] not in closed[i]
                                           for j in J[v] if j < v)]
            mass = sum(weights[i] for i in allowed)
            assert mass >= eta[v] > 0
            for i in allowed:
                nxt[p+(i,)] = prob*weights[i]/mass
        law = nxt
    assert sum(law.values()) == 1
    checked = 0
    for j in range(1, 4):
        for A in combinations(J, j):
            if any(v in J[u] for u, v in combinations(A, 2)):
                continue
            marginal = Counter()
            for p, prob in law.items():
                marginal[tuple(p[x] for x in A)] += prob
            for t, prob in marginal.items():
                bound = Fraction(1)
                for v, i in zip(A, t):
                    bound *= weights[i]/eta[v]
                assert prob <= bound
                checked += 1
    return checked


def independent(g):
    # Exact independent rank with isolated and pendant reductions.
    @lru_cache(None)
    def solve(S):
        if not S:
            return 0
        v = min(S, key=lambda x: len(g[x] & S))
        if len(g[v] & S) <= 1:
            return 1+solve(S-g[v]-{v})
        v = max(S, key=lambda x: len(g[x] & S))
        return max(solve(S-{v}), 1+solve(S-g[v]-{v}))
    return solve(frozenset(g))


def physical(q, edges):
    J = graph(q, edges)
    a = independent(J)
    assert triangle_free(J)
    h, c, e = range(q, q+3)
    g = graph(q+3, [(h, c), (h, e), (c, e)])
    leaves, Y = set(), set()
    for i in range(0, q-1, 2):
        b, t = add(g), add(g)
        leaves.add(t)
        for v in (i, i+1, t):
            edge(g, b, v)
    X, Yprivate = [], []
    for i in range(q):
        X.append(add(g))
        Yprivate.append(add(g))
        edge(g, i, X[-1])
        edge(g, i, Yprivate[-1])
    Z = {add(g) for _ in range(q-a+1)}
    for z in Z:
        for v in Yprivate:
            edge(g, z, v)
    for _ in range(q-2):
        y, t = add(g), add(g)
        leaves.add(t)
        Y.add(y)
        for v in [h, t]+X:
            edge(g, y, v)
    C = 2*q+len(leaves)+2
    # Only hce is a triangle. Remove its edges and omit any one corner.
    bare = induced(g, set(g))
    for v in (h, c, e):
        bare[v] -= {h, c, e}
    assert triangle_free(bare)
    assert max(independent(induced(bare, set(g)-{v})) for v in (h, c, e)) == C
    out = induced(g, set(g)-Y-{h})
    for i in range(q):
        v = len(g)+i
        out[v] = set()
        for w in g[i] | {c}:
            edge(out, v, w)
    assert len(out) == len(g)+1 and triangle_free(out)
    assert independent(out) == C+q-a
    P = next(p for p in permutations(range(q))
             if all(p[i]//2 != p[j]//2 for i, j in edges))
    for i, j in edges:
        edge(out, P[i], P[j])
    assert triangle_free(out) and independent(out) == C
    assert independent(induced(out, leaves | Z | {e} | set(range(q)) |
                               set(range(len(g), len(g)+q)))) == C
    return len(g), len(out), C


if __name__ == "__main__":
    print("weighted marginal comparisons", reuse())
    print("conditional placement comparisons", counts())
    pentagon = [(i, (i+1) % 5) for i in range(5)]
    print("orders and cap", physical(5, pentagon),
          physical(10, pentagon+[(i+5, j+5) for i, j in pentagon]))
