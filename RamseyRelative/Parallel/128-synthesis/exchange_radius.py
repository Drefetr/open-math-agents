"""Exact small controls for ExchangeRadius, with conflicts frozen throughout."""
from fractions import Fraction
from itertools import combinations
from private_exchanges import conflicts, edge, pairs, safe, subsets


def radius_check():
    # A safe base with two users of a supported pair and a bare request.
    top = frozenset(range(4)) | {4}
    outside = frozenset(range(5, 11))
    edges = pairs({0, 1, 5}) | pairs({0, 1, 6})
    edges |= {edge(2, 7), edge(2, 8), edge(3, 9), edge(4, 10),
              edge(5, 7), edge(6, 8), edge(7, 9), edge(8, 10)}
    bad = conflicts(top | outside, edges)
    assert safe(top, bad)
    cap = max(len(u) for u in subsets(top | outside) if safe(u, bad))

    def price(base, x):
        return min(len(d) for d in subsets(base) if safe((base - d) | {x}, bad))

    tests = 0
    for d in subsets(top):
        served = {x for x in outside if price(top - d, x) <= 1}
        for f in subsets(top):
            assert all(price(top - f, x) <= 1 + len(d - f) for x in served)
            tests += 1
        base = top - d
        a = cap - len(base)
        users = {t: set() for t in base}
        for x in served:
            if price(base, x):
                owner = next(t for t in base if safe((base - {t}) | {x}, bad))
                users[owner].add(x)
        for group in users.values():
            assert all(sum(edge(x, y) in edges for y in group - {x}) <= a+1
                       for x in group)
        n = sum(map(len, users.values()))
        p = Fraction(1, 3)
        expected = 0
        for take in subsets(base):
            u = set().union(*(users[t] for t in take))
            expected += 2*len(pairs(u) & edges) * p**len(take)*(1-p)**len(base-take)
            for i in subsets(u):
                if not pairs(i) & edges:
                    assert safe((base - take) | i, bad)
                    assert len(i) <= a + len(take)
        assert expected <= p*n*(a+1)+p*p*cap*n
    return tests


def overlap_check():
    # Omission sets must be disjoint by arrival, not by earlier maximum.
    centres = [{0, 1, 2}, {0, 2, 3}, {0, 1, 4}, {2, 3, 4}]
    losses = [set(), {1}, {2}, {0}]
    h = len(centres)
    assert len(set.union(*losses)) == sum(map(len, losses))
    loads = [sum(z in s for s in centres[:j]) for j, loss in enumerate(losses)
             for z in loss]
    d, total = len(loads), h*(h-1)//2
    assert sum(loads) == total and max(loads) == 3
    overlap = sum(len(x & y) for x, y in combinations(centres, 2))
    assert 2*overlap >= sum(x*(x-1) for x in loads) >= Fraction(total**2, d)-total


if __name__ == "__main__":
    overlap_check()
    print("Directed trimming comparisons:", radius_check())
