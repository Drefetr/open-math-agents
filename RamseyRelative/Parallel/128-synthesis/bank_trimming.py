"""Exact local checks for BankTrimming. No Ramsey data."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from bank_wiring import cycle, internal, subsets
from repeated_opening import links, safe


def menu():
    Q = [(i, (i+1) % 5) for i in range(5)]
    for k in (2, 3, 16):
        # Uniform singleton menus. Resolve all cells jointly for small menus.
        p = F(1, k)
        oriented = [(0,1), (0,4), (1,2), (3,2), (3,4)]
        price = sum(1-(1-p)**sum(x == i for x,y in oriented) for i in range(5))
        if k <= 3:
            actual = sum(len({x for x,y in oriented if rows[x] == rows[y]})
                         for rows in product(range(k), repeat=5))
            assert F(actual, k**5) == price
        if 2*p <= F(1, 8):
            assert not any(i == j for i,j in Q) and k >= 5


def leaves(weights):
    # Test the load exchange only, on the complete contact domain.
    active = next((i for i, x in enumerate(weights) if 0 < x < 1), None)
    if active is None:
        yield F(1), {i for i,x in enumerate(weights) if x}
        return
    j = next(i for i in range(active+1,len(weights)) if 0 < weights[i] < 1)
    a, b = weights[active], weights[j]
    left, right = min(a, 1-b), min(b, 1-a)
    for d, prob in ((-left, right/(left+right)), (right, left/(left+right))):
        z = weights.copy()
        z[active] += d
        z[j] -= d
        for p, A in leaves(z):
            yield prob*p, A


def fractional():
    # Round the column loads. Every integral outcome has a bijection to sites.
    z = [F(x, 4) for x in (1, 2, 3, 3, 1, 3, 3, 4)]
    law = list(leaves(z))
    assert sum(p for p,A in law) == 1 and all(len(A) == 5 for p,A in law)
    B = set(range(len(z)))
    Q = [(i, (i+1) % 5) for i in range(5)]
    for S in subsets(B):
        assert sum(p for p,A in law if S <= A) <= prod(z[i] for i in S)
    for k in (1, 2):
        count = sum(not internal(I,Q) for I in combinations(range(5),k))
        outside = {0, 1, 3, 6}
        bound = F(count, comb(5, k))*sum(prod(z[x] for x in I)
                                         for I in combinations(outside, k))
        total = F(0)
        for p, A in law:
            for order in permutations(A):
                total += p*sum(not internal(I,Q) and all(order[v] in outside for v in I)
                               for I in combinations(range(5), k))/120
        assert 0 < total <= bound
    print("Load products and permutation averages passed:", len(law), "branches")


def exact():
    rng = Random(151)
    B, U = set(range(6)), set(range(6,10))
    Q = [(6,7), (7,8), (8,9)]
    for _ in range(80):
        edges = [(x,y) for x,y in combinations(B,2)
                 if x % 3 != y % 3 and rng.random() < .48]
        f = dict(zip(sorted(U), rng.sample(sorted(B), len(U))))
        H = links(edges,B)
        output = links(edges+Q+list(f.items()), B|U)
        tops = [P for P in subsets(B) if safe(P,H) and
                all(not safe(P | {x},H) for x in B-P)]
        prediction = max(len(P)+max(len(I) for I in subsets({u for u in U if f[u] not in P})
                                    if not internal(I,Q)) for P in tops)
        assert prediction == max(len(T) for T in subsets(B|U) if safe(T, output))
    print("Exact singleton formula passed on 80 hosts.")


def control(h,p):
    # Only the underlying contacts and cap branches need testing. No
    # assumption that these finite sizes carry a particular Ramsey graph.
    cycle(h)
    n = 10*h*p
    U = set(range(0,n,5))
    V = {x+2 for x in U}
    adj = {i:set() for i in range(n)}
    for i in range(n):
        j = (i//(10*h))*10*h+(i+1) % (10*h)
        adj[i].add(j)
        adj[j].add(i)
    for x,y in product(U,V):
        if x % 2 != y % 2:
            adj[x].add(y)
            adj[y].add(x)
    for x,y in combinations(U,2):
        if x % 2 == y % 2:
            assert len(adj[x] & adj[y] & V) == h*p
    assert all(not adj[u] & U for u in U)
    assert all(adj[u+1] <= U | V for u in U)
    assert len({u+1 for u in U}) == 2*h*p
    assert sum(len(adj[x]-U-V) for x in set(adj)-U-V) == 4*h*p


if __name__ == "__main__":
    menu()
    fractional()
    exact()
    for h in (2, 4, 7):
        control(h,h*h)
    print("Payment counts and both parity obstructions passed.")
