"""Exact finite checks for LinearFrequencies, independent of asymptotic inputs."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from shared_diamond_payments import sets, forbidden, safe


def edge(x, y):
    return frozenset((x, y))


def moments():
    seed, reserve = set(range(3)), set(range(3, 9))
    edges = {edge(i, 3+(i-2) % 6) for i in reserve}
    edges |= {edge(0, 3), edge(0, 5), edge(1, 5), edge(1, 7),
              edge(2, 6), edge(2, 7)}
    fs = forbidden(seed | reserve, edges)
    blockers = {x: {i for i in seed if edge(i, x) in fs} for x in reserve}
    assert blockers[3] & blockers[5] and not blockers[6]
    assert all(edge(2, x) not in fs for x in (6, 7))
    xi, rho = Q(1, 3), Q(1, 9)
    law = []
    for j in sets(seed):
        possible = {x for x in reserve if not j & blockers[x]}
        prob = xi**(len(seed)-len(j))*(1-xi)**len(j)
        for y in sets(possible):
            p = prob
            for x in possible:
                rate = rho/xi**len(blockers[x])
                p *= rate if x in y else 1-rate
            if p:
                law.append((p, j, y))
                for i in sets(y):
                    if not any(e <= i for e in edges):
                        assert safe(i | j, fs)
    assert sum(p for p, _, _ in law) == 1
    for x in reserve:
        assert sum(p for p, _, y in law if x in y) == rho
    inside = [e for e in edges if e <= reserve]
    for e in inside:
        assert sum(p for p, _, y in law if e <= y) == rho**2
    assert sum(p for p, _, y in law if {3, 5} <= y) > rho**2
    # Treating marked contacts as blockers would spoil the edge moment.
    assert {i for i in seed if edge(i, 6) in edges and edge(i, 7) in edges} == {2}
    bias = [(p*len(y)/(rho*len(reserve)), j, y) for p, j, y in law if y]
    assert sum(p for p, _, _ in bias) == 1
    for i in seed:
        deg = sum(i in blockers[x] for x in reserve)
        assert sum(p for p, j, _ in bias if i in j) == (
            (1-xi)*(1-Q(deg, len(reserve))))
    assert sum(p*2*sum(e <= y for e in inside)/len(y)
               for p, _, y in bias) == 2*rho*len(inside)/len(reserve)
    return len(law)


def mixture():
    # Complete tripartite control. Every seed sees every filler, yet a
    # bipartite answer with both shores occupied is safe using the old tip.
    s, r, tip = {0, 1}, set(range(2, 8)), 8
    edges = {edge(i, x) for i, x in product(s, r)}
    edges |= {edge(i, tip) for i in s | r}
    fs = forbidden(s | r | {tip}, edges)
    assert not safe({0, 2}, forbidden(s | r, edges))
    assert safe({0, 2}, fs)
    eps, size = Q(1, 4), 4
    lam = 1-eps/2
    p = {0: Q(3, 4), 1: Q(1, 2)}
    p.update({x: (size-sum(p.values()))/len(r) for x in r})
    # All seeds available. Thin by one random number and fill uniformly.
    theta = {i: p[i]/lam for i in s}
    levels = sorted({Q(0), Q(1), *theta.values()})
    law = []
    for a, b in zip(levels, levels[1:]):
        j = {i for i in s if theta[i] >= b}
        k = size-len(j)
        for y in combinations(r, k):
            law.append((lam*(b-a)/comb(len(r), k), j | set(y)))
    loads = {x: sum(t for t, y in law if x in y) for x in r}
    assert all(loads[x] <= p[x] for x in r)
    assert all((p[x]-loads[x])/(1-lam) == Q(size, len(r)) for x in r)
    law.extend(((1-lam)/comb(len(r), size), set(y))
               for y in combinations(r, size))
    assert sum(t for t, _ in law) == 1
    assert all(len(y) == size and safe(y, fs) for _, y in law)
    assert all(sum(t for t, y in law if i in y) == p[i] for i in p)
    assert sum(t for t, y in law if s <= y) >= (1-eps/4)*p[1]
    contacts = {i: {i % 3, 4} for i in s | r}
    total = sum(p[i]*len(contacts[i]) for i in p)
    reach = sum(t*len(set.union(*(contacts[i] for i in y))) for t, y in law)
    assert total >= reach+(1-eps/4)*p[1]
    return len(law)


if __name__ == "__main__":
    print("LinearFrequencies passed, moment outcomes and mixture terms:",
          moments(), mixture())
