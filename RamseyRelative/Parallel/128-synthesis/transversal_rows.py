"""Controls for TransversalRows.md. No Ramsey table is used."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def count_rows():
    # Two five-point banks, missing a cyclic band of contacts.
    a, b = set(range(5)), set(range(5, 10))
    r, q = 2, 2
    for width in (1, 3, 5):
        graph = {edge(i, j) for i in a for j in b if (j-i) % 5 >= width}
        graph |= {edge(0, 1), edge(6, 7)}
        def probability(i, j):
            good = 0
            for row in product(*([a]*i + [b]*j)):
                if len(set(row)) == i+j and not any(e <= set(row) for e in graph):
                    good += 1
            return Fraction(good, 5**(i+j))
        rho, step, final = probability(1, 1), probability(2, 1), probability(2, 2)
        assert rho == Fraction(width, 5)
        # For r=2 the conditional bound also has a direct finite test.
        for bank in [a, b]:
            for u in powers(bank):
                if len(u) >= 3:
                    assert sum(edge(i, j) not in graph for i, j in combinations(u, 2)) * 3 >= comb(len(u), 2)
        assert final <= step <= rho
        d, e = comb(r+1, 2), 1+r
        c = Fraction(1, 2*comb(d, r))
        assert final >= c**e*rho**(r**q)-Fraction(2*d*r*e, 5)
        if width == 1:
            assert final == 0  # a positive density alone at small size is insufficient
        else:
            assert final > 0
    # Nonvacuous lower bound, two edgeless disjoint parts of size n.
    n = 100000
    exact = Fraction(n-1, n)**2
    assert exact >= c**e-Fraction(2*d*r*e, n) > 0


def decode():
    a, b = set(range(5)), set(range(5, 10))
    x, shared, extra = [10, 11], [12, 13], [14, 15]
    banks = [a | set(shared), b | set(shared)]
    old = set(range(16))
    g = {edge(i, j) for i in a for j in b if j != i+5}
    for i in range(2):
        g |= {edge(x[i], shared[i]), edge(x[i], extra[i])}
    # Factor the old selection into the bank part and two stars.
    choices = [u | v for u in safe(a | b, {e for e in g if e <= a | b})
               for v in safe(old-a-b, {e for e in g if not e & (a | b)})]
    cap = max(map(len, choices))
    assert cap == 9
    sites, y, z = set(range(16, 21)), [16, 18], [21, 22]
    template = {edge(16+i, 16+(i+1) % 5) for i in range(5)}
    rows = {16+i: {i, i+5} for i in a}
    for j in powers(sites):
        if not any(e <= j for e in template):
            assert len(j) <= 2
            for bank in banks:
                assert len(bank & set().union(*(rows[v] for v in j))) >= len(j)
    f = g | template | {edge(i, v) for i in sites for v in rows[i]}
    for i in range(2):
        f.add(edge(x[i], y[i]))
        f |= {edge(z[i], u) for u in nb(g, x[i]) | nb(template, y[i])}
    assert conflicts(old | sites | set(z), f) == f
    fresh = sites | set(z)
    states, best = set(), 0
    for part in safe(fresh, {e for e in f if e <= fresh}):
        blocked = set().union(*(nb(f, i) for i in part))
        for orig in choices:
            if orig & blocked:
                continue
            t, actual = set(orig), part & sites
            virtual = set()
            for i in range(2):
                if z[i] in part:
                    if x[i] in t:
                        virtual.add(y[i])
                        assert shared[i] not in t
                    else:
                        t.add(x[i])
            j = actual | virtual
            assert not any(e <= j for e in template)
            assert not any(e <= t for e in g)
            assert len(t)+len(j) == len(orig)+len(part)
            d = cap-len(t)
            if d < 2:
                eligible = [i for i, bank in enumerate(banks) if len(bank-t) <= d]
                assert len(eligible) == 1
                states.add((eligible[0], len(virtual)))
                assert len(banks[eligible[0]]-t) >= len(j)
            best = max(best, len(t)+len(j))
    assert best == cap and states == set(product(range(2), repeat=2))


if __name__ == "__main__":
    count_rows()
    decode()
    print("Product counts, simultaneous rows and both decoded covering choices passed.")
