"""Finite regressions for TraceBatches. Only standard-library arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def parts(a, k):
    return [frozenset(x) for x in combinations(a, k)]


def cycle(i):
    return {(i-1) % 5, (i+1) % 5}


def sampling():
    # Deterministic, deliberately biased choice in each uniform sample.
    a = range(5)
    choices = [next(b for b in parts(z, 2) if all(not cycle(x) & b for x in b))
               for z in parts(a, 3)]
    for k in range(6):
        for b in parts(a, k):
            mass = Q(sum(x <= b for x in choices), len(choices))
            assert mass <= comb(3, 2)*Q(k, 5)**2
    for x in a:
        assert Q(sum(x in c for c in choices), len(choices)) <= Q(3, 5)


def contacts():
    # Two label pentagons joined by a matching, plus a site pentagon.
    sites = range(5)
    rows = [{(a, x) for a in range(2) for x in cycle((v+a) % 5)}
            for v in sites]
    for v, row in enumerate(rows):
        for (a, x), (b, y) in combinations(row, 2):
            assert (a != b or y not in cycle(x)) and x != y
        for w in cycle(v):
            assert not row & rows[w]
    for j in range(1, 6):
        for chosen in parts(sites, j):
            if any(cycle(x) & chosen for x in chosen):
                continue
            hits = set.union(*(rows[v] for v in chosen))
            for a in range(2):
                # Expansion with one extra point for covering error.
                assert sum(b == a for b, _ in hits) >= j+1


def criterion():
    # A finite template of 4 disjoint pentagons and disjoint lists.
    # The cross degree is u/10000, contributing u^2/10000 ordered pairs.
    u, m, s, g, t, h = 10**6, 20, 8, 2, 3, 0
    L = t*(t+1)//2
    collision = Q(4*L**2*(u*(u//10000)+g*u), u*u)
    cost = collision
    for j in range(1, s+1):
        b = j+h-1
        cost += comb(m-1, j-1)*comb(u, b)*(2*comb(L, t)*Q(b, u)**t)**j
    assert collision < cost < Q(1, 4)
    assert Q(4*L**2*u*u, u*u) > Q(1, 4)  # complete crossing


def deletion():
    # Overlaps, changes in representatives and a discarded list.
    lists = [set(range(i, i+6)) for i in (0, 1, 3, 4)]
    freq = {x: sum(x in a for a in lists) for x in range(10)}
    u, g = 3, 1
    for k in range(3):
        for deleted in parts(range(10), k):
            gone = set(deleted)
            charged = set()
            total = bill = 0
            for step in range(4):
                live = [set(sorted(a-gone, reverse=bool(step % 2))[:u])
                        for a in lists if len(a-gone) >= u]
                if not live:
                    break
                def charge(i, x):
                    return g*sum(x in a for a in live)+sum(
                        (x-y) % 2 for j, a in enumerate(live) if j != i for y in a)
                val, i, x = max((charge(i, x), i, x)
                                for i, a in enumerate(live) for x in a)
                assert val*u >= max(sum(charge(j, y) for y in a)
                                    for j, a in enumerate(live))
                total += val
                bill += g*freq[x]
                for y in set.union(*(a for j, a in enumerate(live) if j != i), set()):
                    if (x-y) % 2:
                        e = frozenset((x, y))
                        assert e not in charged
                        charged.add(e)
                        bill += freq[y]
                assert total <= bill
                gone.add(x)


if __name__ == "__main__":
    sampling()
    contacts()
    criterion()
    deletion()
    print("Batch sampling, simultaneous hits, rational criterion and charges passed.")
