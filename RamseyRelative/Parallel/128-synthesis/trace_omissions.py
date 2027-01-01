"""Physical and probability checks for TraceOmissions. Standard library only."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

from candidate_reset import safe, compatible
from class_concentration import attach, projection, table
from contact_tables import edge, add, subs, triangle_free
from exterior_rows import conflicts
from first_step_rows import paths
from heavy_wiring import graph


def probability(D, H, p, j):
    hits = [x for x in subs(H) if all(x & e for e in D)]
    tau = min(map(len, hits))
    actual = sum(p**len(x)*(1-p)**(len(H)-len(x)) for x in hits)
    bound = (1-(1-p)**j)**tau
    assert actual <= bound
    return tau, bound


def trial(rng, stats, base, L, R, a, b, k, g):
    W = set(base)
    old = attach(base, [R]*b)
    B = set(old)-W
    G = attach(old, [L]*a)
    A = set(G)-set(old)
    bans = conflicts(G)
    c = max(table(G, W).values())
    d = c-max(len(S)+a+b for S in subs(W) if safe(S | A | B, bans))
    if (not d and L & R) or k >= b+d:
        return
    F = projection(G, [L, R], rng)
    H = L
    if rng.randrange(2):
        load = Counter()
        for y in R:
            N = {x for x in L if y in F[x]}
            if len(N) <= k:
                load.update(N)
        H = {x for x in L if k*load[x] >= b+d}
    Z = set()
    for z in W-(L | R):
        if not G[z] & (Z | L | R):
            Z.add(z)
    stats['lists'] += bool(Z)
    j = 1+int(any(G[x] & L for x in L))
    n = comb(g, k)
    assert n <= a
    families = {}
    for S in subs(old):
        if not safe(S, bans) or not compatible(G, Z, S):
            continue
        v = min(A)
        D = frozenset(frozenset((e-{v}) & H) for e in bans if v in e and e-{v} <= S)
        if D and all(D):
            families[D] = min(families.get(D, c), c-len(S))
    price = 0
    for D, deficit in families.items():
        tau, bound = probability(D, H, Fraction(k, g), j)
        assert tau >= a-deficit
        if deficit < n-comb(g-j, k):
            price += Fraction(n, deficit+1)*bound
    stats['positive prices'] += price > 0
    stats['marked links'] += j == 2
    stats['two colour unions'] += k == 2
    # Enumerate every colouring on the small trial, install one paid list.
    bad, good = 0, None
    for seq in product(range(g), repeat=len(H)):
        colour = dict(zip(H, seq))
        X = [{x for x in H if colour[x] in I} for I in combinations(range(g), k)]
        if any(sum(all(e & U for e in D) for U in X) > deficit
               for D, deficit in families.items()):
            bad += 1
        else:
            good = X
    assert Fraction(bad, g**len(H)) <= price
    if good is None:
        return
    rows = [L | (B if not d else set())]+[L]*(a-n)
    for U in good:
        rows.append((L-U) | (R-set().union(*(F[x] for x in L-U))) | Z)
    out = attach(old, rows)
    assert len(out) == len(G)+1
    stats['outputs'] += 1
    for S, val in table(out, set(old)).items():
        if val <= c:
            continue
        T = S | A
        assert len(T) == c and safe(T, bans) and not T & B and compatible(G, Z, T)
        v = min(B)
        blocks = [e-{v} for e in bans if v in e and e-{v} <= T]
        assert paths(F, blocks) >= k+1
        stats['path witnesses'] += 1


def independent_rank(G):
    # Direct maximum independent set, branching only on physical vertices.
    neighbours = [sum(1 << y for y in G[x]) for x in G]

    @lru_cache(None)
    def search(mask):
        if not mask:
            return 0
        # A leaf can always be included. Twins enter or leave together.
        twins = {}
        for x in G:
            if mask >> x & 1:
                N = mask & neighbours[x]
                if N.bit_count() <= 1:
                    return 1+search(mask & ~(N | (1 << x)))
                twins[N] = twins.get(N, 0) | (1 << x)
        N = max(twins, key=int.bit_count)
        rest = mask & ~twins[N]
        return max(search(rest), twins[N].bit_count()+search(rest & ~N))
    return search


def control(E):
    a, h, q, t = 2, 3, 2, 3
    G = graph(0, [])

    def group(w):
        return {add(G) for _ in range(w)}

    def join(X, Y):
        for x, y in product(X, Y):
            edge(G, x, y)

    def device(s, w):
        U, V, P = [[group(w) for _ in range(s)] for _ in range(3)]
        for i in range(s):
            for x, y in zip(sorted(U[i]), sorted(V[i])):
                edge(G, x, y)
            join(P[i], V[i])
            for j in range(s):
                if i != j:
                    join(P[i], U[j])
        return U, P

    L = group(h)
    z = sorted(group(h))
    U, _ = device(h, q)
    _, P = device(len(E), t)
    for x in L:
        edge(G, x, z[x])
        join({x}, U[x])
    for i, e in enumerate(E):
        join(P[i], {z[x] for x in e})
    B = group(q)
    join(B, set().union(*U))
    original = attach(G, [L]*a)
    c = h*q+q+len(E)*t+t+h
    assert triangle_free(original)
    assert independent_rank(original)((1 << len(original))-1) == c
    lifted = attach(original, [L | set().union(*P)])
    assert triangle_free(lifted)
    assert independent_rank(lifted)((1 << len(lifted))-1) == c
    alpha = independent_rank(G)
    ok = 0
    for X in product(list(subs(L)), repeat=a):
        rows = [L | B]+[(L-D) | set().union(*(U[x] for x in D)) for D in X]
        # All rows independent, so enumerate the sites then solve the old part.
        assert triangle_free(attach(G, rows))
        cap = max(len(I)+alpha(sum(1 << x for x in set(G)-set().union(*(rows[i] for i in I))))
                  for I in subs(range(a+1)))
        predicted = set().union(*X) == L and not any(e <= D for e in E for D in X)
        assert (cap <= c) == predicted
        ok += predicted
    return ok


if __name__ == '__main__':
    rng, stats = Random(151), Counter()
    L, R = set(range(3)), set(range(3, 6))
    trial(rng, stats, graph(6, list(product(L, R))), L, R, 2, 2, 1, 2)
    trial(rng, stats, graph(6, list(product(L, R))), L, R, 3, 3, 2, 3)
    H = set(range(4))
    small = [frozenset(e) for e in subs(H) if 1 <= len(e) <= 2]
    for D in subs(small):
        if D:
            for p in (Fraction(1, 3), Fraction(2, 3)):
                probability(D, H, p, max(map(len, D)))
    print('2046 exact random cover bounds passed')
    for _ in range(480):
        base = graph(6, [])
        for x, y in combinations(base, 2):
            if rng.random() < .42 and all(not base[v] & base[x] & base[y]
                                          for v in base[x] & base[y]):
                edge(base, x, y)
        links = [set(s) for s in subs(base) if s and all(
            not base[x] & base[y] & s for x, y in combinations(s, 2) if x in base[y])]
        args = rng.choice([(2, 2, 1, 2), (3, 3, 2, 3), (3, 2, 1, 3)])
        trial(rng, stats, base, *rng.sample(links, 2), *args)
    print(dict(stats))
    assert all(stats.values())
    assert control([{0, 1}, {1, 2}]) > 0
    assert control([{0, 1}, {1, 2}, {0, 2}]) == 0
    print('All 128 overlapping omission menus and both extra rows passed')
