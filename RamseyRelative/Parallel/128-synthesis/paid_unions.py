"""Finite checks for PaidUnions.md. No asymptotic claim is tested here."""
from itertools import combinations, product
from math import prod
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def decode():
    # Margin one. The two actual rows on independent sites can overlap.
    q, template = {0, 1, 2}, {edge(0, 1)}
    labels = [(3, 0, 5), (4, 2, 6)]
    rows = {0: {10, 11}, 1: {12, 13}, 2: {10, 12}}
    g = {edge(3, 7), edge(3, 8), edge(4, 9), edge(4, 14),
         edge(4, 15), edge(14, 15), edge(3, 16)}
    base = set(range(7, 17))
    bases = [base - {7}, base - {16}]
    h = base | {3, 4}
    f = g | template | {edge(i, w) for i in q for w in rows[i]}
    for x, y, z in labels:
        f.add(edge(x, y))
        f.update(edge(z, w) for w in nb(g, x) | nb(template, y))
    out = h | q | {5, 6}
    bad = conflicts(out, f)
    old = conflicts(h, g)
    assert old | template <= bad
    assert all(not set.intersection(*(nb(f, i) for i in t))
               for t in bad if len(t) == 3)
    states = set()
    count = 0
    for new in powers(out - h):
        tests = [a & h for a in bad if a - h <= new]
        if not all(tests):
            continue
        for orig in safe(h, g):
            if any(a <= orig for a in tests):
                continue
            count += 1
            u, actual, virtual = set(orig), new & q, set()
            for x, y, z in labels:
                if z in new:
                    if x in u:
                        virtual.add(y)
                    else:
                        u.add(x)
            assert not any(a <= u for a in old)
            assert not actual & virtual
            assert not any(a <= actual | virtual for a in template)
            d, v = len(actual), len(virtual)
            assert len(u) + d + v == len(orig) + len(new)
            assert all(len(b - u) >= d + int(d > 0) + 2*v for b in bases)
            states.add((d, v, len(u - orig)))
    assert {(1, 1, 0), (0, 2, 0), (0, 0, 2), (2, 0, 0)} <= states
    return count


def covers():
    # C=4, b=1, t=1. Test the set-system implication alone.
    e = set(range(9))
    bases = [set(), {0, 1, 2, 3}, {1, 2, 3, 4}]
    thresholds = [3, 5, 5]
    family = [set(t) for t in combinations(e, 4)
              if all(len(a | set(t)) > c for a, c in zip(bases, thresholds))]
    for z in combinations(e, 2):
        assert any(all(len((a | t) - set(z)) > c
                       for a, c in zip(bases, thresholds)) for t in family)
    checks = 0
    for radius in (0, 1):
        reps = []
        for t in family:
            if all(len(t - other) > radius for other in reps):
                reps.append(t)
        for w in product(range(3), repeat=len(e)):
            if sum(w) != 4:
                continue
            # theta=log 2. Check even the stronger product before relaxation.
            def price(d, c):
                return 2**(len(d)-c+radius-1)*prod(1-w[i]/4 for i in d)
            total = sum(min(price(a | t, c) for a, c in zip(bases, thresholds))
                        for t in reps)
            assert total >= 1
            checks += 1
    return checks


if __name__ == "__main__":
    print("Decoded selections", decode())
    print("Fractional covers", covers())
