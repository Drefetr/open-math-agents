"""Independent integer audit for a clean support of order 25, using Python 3.10+.

Imported: the private group bounds in Coverage.md and the counting inequality
in closure43/Prices.md (using RestoreOne and R(3,8)). No other checker is read.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def splits():
    """Assign singles to W, the private group, or neither, before pricing."""
    counts = []
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        good = 0
        # Triangle-free labelled graphs on at most five marked singles.
        for mask in range(1 << len(pairs)):
            edges = {p for t, p in enumerate(pairs) if mask >> t & 1}
            if any(set(combinations(tri, 2)) <= edges for tri in combinations(range(n), 3)):
                continue
            good += 1
            for assignment in product("wp-", repeat=n):
                j = assignment.count("w")
                b = assignment.count("p")
                # c-2l/5 >= q and w2 >= 2q-(P+b)+1, for one nonempty group.
                if 5*j < 2*n or 2*j+b-n < 1:
                    continue
                if all(assignment[i] != assignment[k] or assignment[i] == "-"
                       for i, k in edges):
                    break
            else:
                raise AssertionError((n, edges))
        counts.append(good)
    assert counts == [1, 2, 7, 41, 388]
    print("Marked single graphs", counts)


# Private bounds by (anchor count, number of W positions).
Z = (17, 13, 8, 5, 2, 0)
CAP = {(8, 17): 21, (8, 16): 27,
       (9, 13): 18, (9, 12): 26, (9, 11): 30,
       (10, 8): 24, (10, 7): 30, (10, 6): 33, (10, 5): 35,
       (11, 5): 22, (11, 4): 26}


@cache
def floor(d, free=0, private=0):
    """First feasible w2 at each q, with the award from extra positions."""
    candidates = []
    for q in range(43):
        z = 42-q+free
        if z > Z[d-8]:
            continue
        bound = CAP.get((d, z), d*min(5, 14-d))
        for w2 in range(q, 85):
            if 2*q + private <= w2 + bound:
                candidates.append(30*(w2+q))
                break
    return min(candidates)


def price(d):
    return 25 if d == 8 else 55


def inner():
    floors = [floor(d) for d in range(8, 14)]
    assert floors == [1560, 1890, 2250, 2520, 2880, 3390]
    for d in range(8, 14):
        for k in range(14-d):
            assert k*(60*d-price(d)) + 665*(d-8) + 455*(13-d-k) <= 715+floor(d)
    print("Inner floors", floors)


# All losses and prices are integers. Payments have denominator dividing 60.
SCALE = 60


@cache
def payment(d, partners):
    best = floor(d)
    if d in (9, 10) and any(h == 2 for _, h in partners):
        best = max(best, floor(d, private=1))
    free = sum(h == 0 for _, h in partners)
    best = max(best, floor(d, free=free))
    # At a single exterior incidence use only the best enlargement.
    for size in range(1, min(13-d, len(partners))+1):
        for choices in combinations(partners, size):
            if all(h <= 1 for _, h in choices):
                cost = sum(60*(13-p) for p, _ in choices)
                best = max(best, floor(d+size)-cost)
    return (best-floor(d))*(SCALE//(13-d))


def independent_cases(deg):
    """Exact non-singleton Venn cells. Works when at most one contact is marked."""
    k = len(deg)
    cells = [m for m in range(1, 1 << k) if m.bit_count() >= 2]
    # With U=V=30, a cell of multiplicity i=2,3 costs 30 or 90.
    # At 7 units even the largest total price cannot cause a failure.
    cheap = 7*30 + 55 - sum(map(price, deg))
    assert cheap >= (5 if k == 2 else 88)
    for sizes in product(*(range(7 if m.bit_count() == 2 else 3) for m in cells)):
        loss = sum(n*(2*m.bit_count()-3) for m, n in zip(cells, sizes))
        if loss >= 7:
            continue
        singles = [d-sum(n for m, n in zip(cells, sizes) if m >> i & 1)
                   for i, d in enumerate(deg)]
        if min(singles) < 0 or sum(singles) + sum(sizes) > 25-k:
            continue
        # One cell table supplies the intersections at BOTH ends of each pair.
        transfers = 0
        for i, d in enumerate(deg):
            partners = []
            for j, p in enumerate(deg):
                if i == j:
                    continue
                both = (1 << i) | (1 << j)
                h = sum(n for m, n in zip(cells, sizes) if m & both == both)
                partners.append((p, h))
            transfers += payment(d, tuple(partners))
        # A possible marked singleton charge can only increase the surplus.
        yield SCALE*(30*loss + 55 - sum(map(price, deg))) + transfers


def exterior():
    # k=0,1 follow by the intercept alone. k>=4 follows by charging each
    # incidence at least 215 and allowing all 25 positions to be reached.
    assert price(8) <= 55
    assert min(30*d-price(d) for d in range(8, 13)) == 215
    for k in range(4, 14):
        assert k*215 - 30*25 + 55 >= 165
    for k, target in [(2, 5), (3, 88)]:
        mixed, independent = [], []
        for deg in combinations_with_replacement(range(8, 13), k):
            independent.extend(independent_cases(deg))
            # For >=2 marked contacts try every subset and every union size.
            for mark in range(1 << k):
                if mark.bit_count() < 2:
                    continue
                hit = sum(d for i, d in enumerate(deg) if mark >> i & 1)
                for union in range(max(deg), min(sum(deg), 25-k+mark.bit_count())+1):
                    repeats = sum(deg)-union
                    single = max(0, hit-2*repeats)
                    mixed.append(30*repeats+12*single+55-sum(map(price, deg)))
        assert min(independent) == SCALE*target
        assert min(mixed) >= target
        print("k", k, "Venn cases", len(independent), "mixed cases", len(mixed),
              "minimum surpluses", min(independent)//SCALE, min(mixed))


def total():
    # Assign zero to every vertex with k<=2, including profitable pairs.
    # The bound on triples at each of 25 positions applies to the SAME set.
    costs = []
    for triples in range(43):
        for larger in range(43-triples):
            allowed = 27-(42-triples-larger)
            if 3*triples <= 25*allowed:
                costs.append((88*triples+165*larger, triples, larger))
    budget = 25*715+42*55-665*28
    assert min(costs) == (1573, 16, 1)
    assert min(costs)[0] > budget == 1565
    print("Minimum surplus", min(costs)[0], "budget", budget)


if __name__ == "__main__":
    splits()
    inner()
    exterior()
    total()
