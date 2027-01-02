"""Exact finite tests for OrderedOptions. No Ramsey values are assumed."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import log
from sampled_returns import subsets, conflicts, safe


V = set(range(7))
E = [{0, 1}, {1, 2}, {2, 3}, {3, 0}, {4, 5}, {5, 6}, {4, 6}]
F = conflicts(V, E)
opts = [({0, 2}, {0, 1, 2, 3}, 2),
        ({1}, {0, 1, 2}, 1),
        ({4, 5}, {4, 5, 6}, 2),
        ({6}, {4, 6}, 1),
        ({0, 1}, {0, 1}, 1),
        ({2, 3}, {2, 3}, 1)]
fixed = range(4)
all_ids = range(len(opts))


def restore(order):
    paid = set()
    guaranteed = 0
    history = []
    for i in order:
        b, d, k = opts[i]
        gain = max(0, k-len(b & paid))
        guaranteed += gain
        history.append((i, paid.copy(), gain))
        paid.update(d)
    left = conflicts(V-paid, E)
    for t in subsets(V-paid):
        if not safe(t, left):
            continue
        s = set(t)
        for i, before, gain in reversed(history):
            b, d, k = opts[i]
            assert not s & d
            response = next(a for a in subsets(b) if len(a) == k and safe(s | a, F))
            assert len(response-before) >= gain
            s |= response-before
        assert safe(s, F) and len(s) >= len(t)+guaranteed


def races(coeff, budget):
    w = [coeff[i]*Q(k, len(d))**2 for i, (_, d, k) in enumerate(opts[:4])]
    total = sum(w)
    price = sum(w[i]*len(opts[i][1]) for i in fixed)
    u = [sum(coeff[i] for i in fixed if x in opts[i][0]) for x in range(7)]
    offer = [sum(w[i] for i in fixed if x in opts[i][0]) for x in range(7)]
    touch = [sum(w[i] for i in fixed if x in opts[i][1]) for x in range(7)]
    region = set().union(*(opts[i][0] for i in fixed))
    assert sum(touch) == price
    assert sum(u[x]*offer[x]/touch[x] for x in V) >= price
    # Dynamic program for first returns by the hard stopping time.
    probabilities = [[Q(0)]*7]
    for remaining in range(1, budget+1):
        row = []
        for x in range(7):
            val = offer[x]
            for i in fixed:
                d = opts[i][1]
                if x not in d:
                    val += w[i]*probabilities[max(0, remaining-len(d))][x]
            row.append(val/total)
            assert row[-1] >= offer[x]/(touch[x]+price/remaining)
        probabilities.append(row)
    assert sum(u[x]*probabilities[-1][x] for x in V) >= price*budget/(budget+len(region))


def prices(tie):
    z = set()
    a = [Q(0)]*len(V)
    while True:
        ratios = [(Q(max(0, k-len(b & z)), len(d-z)), tie.index(i), i)
                  for i, (b, d, k) in enumerate(opts) if d-z]
        if not ratios or max(ratios)[0] == 0:
            break
        ratio, _, i = max(ratios)
        d = opts[i][1]
        for x in d-z:
            a[x] = ratio
        z |= d
    assert sum(a) <= 4
    for b, d, k in opts:
        r = k/len(d)
        bound = k if r == 1 else k+(len(d)-k)*log(1-r)
        assert sum(a[x] for x in b)+1e-12 >= bound >= k*k/(2*len(d))-1e-12


if __name__ == "__main__":
    for b, d, k in opts:
        for t in subsets(V-d):
            if safe(t, F):
                assert any(safe(t | a, F) for a in subsets(b) if len(a) == k)
    for perm in permutations(all_ids):
        prices(perm)
        restore(perm)
    restore([3, 3, 4, 3])
    for h in product([1, 2, 7], repeat=4):
        races(h, 13)
    print("Reverse restorations, adaptive prices and stopped weighted races passed.")
