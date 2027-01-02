"""Exact conditional laws and direct ranks, without numerical Ramsey inputs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from repeated_opening import links, rank, safe
from two_tables import subsets


def lower(n, z, k):
    return sum(comb(n, i)*z**i*(1-z)**(n-i) for i in range(min(k, n+1)))


def nu(edges):
    # Direct recursion on a left vertex.
    if not edges:
        return 0
    a = min(x for x, y in edges)
    rest = {(x, y) for x, y in edges if x != a}
    return max([nu(rest)]+[1+nu({(x, y) for x, y in rest if y != b})
                           for i, b in edges if i == a])


def experiment(old, outside, p, counts):
    A, B = set(range(3)), set(range(3, 6))
    V = A | B | outside
    H = links(old, V)
    assert all(not L for L in H.values())
    E = {(i, j) for i, j in product(A, B)
         if not any(frozenset((i, x)) in H and frozenset((j, x)) in H
                    for x in outside)}
    D = max(sum(frozenset(e)^frozenset(f) in H for f in E) for e in E)
    z = p*(1-p)**D
    law = []
    tops = [S for S in subsets(V) if safe(S, H) and
            all(not safe(S | {v}, H) for v in V-S)]
    for L in subsets(E):
        out = links(old+list(L), V)
        if any(out.values()):
            continue
        predicted = max(len(S)-nu({(x, y) for x, y in L if x in S and y in S})
                        for S in tops)
        assert predicted == rank(out, V)
        law.append((L, p**len(L)*(1-p)**(len(E)-len(L)), predicted))
        counts[0] += 1
    mass = sum(w for L, w, _ in law)
    bounds = {}
    for X, Y in product(subsets(A), subsets(B)):
        R = E & set(product(X, Y))
        weights = [F(0)]*4
        for L, w, _ in law:
            weights[nu(L & R)] += w
        for k in range(1, min(len(X), len(Y))+1):
            c = min(sum(x not in U and y not in W for x, y in R)
                    for U in combinations(X, k-1) for W in combinations(Y, k-1))
            bound = lower(c, z, k)
            if len(R) == len(X)*len(Y):
                u, v = len(X)-k+1, len(Y)-k+1
                alt = (1-z)**(u*v)
                for i in range(1, k):
                    alt /= 1-(1-z)**i
                if alt < bound:
                    counts[3] += 1
                bound = min(bound, alt)
            assert sum(weights[:k]) <= mass*bound
            bounds[frozenset(X), frozenset(Y), k] = bound
            counts[1] += 1
    for c in range(max(map(len, tops))):
        events = {(frozenset(S & A), frozenset(S & B), len(S)-c)
                  for S in tops if len(S) > c}
        bill = sum(bounds.get(key, F(1)) for key in events)
        assert sum(w for _, w, rank_ in law if rank_ > c) <= mass*bill
        counts[2] += bill < 1


def constants():
    for a in [65536, 10**6, 10**8]:
        for b in [a, 5*a, a*a]:
            r, h = a//65536, a//1024
            k = r+2*h
            L = (a-r-k+1)*(b-r-k+1)
            assert F(L, 8*(b+1)) >= F(a, 64) >= 2*k
            assert r*r < 2**(3*a//2048)
    # Complete empty-shore interiors: large representative protects
    # smaller demands even for an installation sharing endpoints.
    p = F(1, 2)
    assert lower(9, p, 2) < 1
    assert nu({(0, 3), (0, 4), (1, 4), (2, 5)}) == 3


if __name__ == "__main__":
    totals = [0, 0, 0, 0]
    for p in [F(1, 5), F(1, 2), F(4, 5)]:
        experiment([], set(), p, totals)
        experiment([(0, 1), (1, 2), (3, 4), (4, 5)], set(), p, totals)
        experiment([(0, 1), (4, 5), (0, 6), (3, 6)], {6}, p, totals)
    constants()
    assert all(totals)
    print("direct ranks, exact matching tails, strict bills, row improvements", totals)
