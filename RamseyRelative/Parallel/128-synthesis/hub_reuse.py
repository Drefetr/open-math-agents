"""Finite checks for HubReuse, without searching Ramsey orders."""
from collections import Counter
from itertools import combinations_with_replacement, product

from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from joint_parts import cap
from return_joins import induced


def banks():
    checked = 0
    for n in (4, 5, 6):
        sets = subs(range(n))
        # Monotone unit-Lipschitz prices with different active traces.
        for prices in ({S: len(S) for S in sets},
                       {S: min(len(S-{0}), 1+len(S-{1, 2})) for S in sets}):
            for a in (2, 3):
                rows = [S for S in sets if prices[S] >= a]
                for t, Z in product((2, 3), (set(), {1})):
                    if not rows:
                        continue

                    def charge(L):
                        m = Counter(x for I in L for x in I-Z)
                        return sum(m.values())-len(m), sum(v > 1 for v in m.values())

                    options = [(charge(L), L) for L in combinations_with_replacement(rows, t)]
                    b = min(value[1] for value, _ in options)
                    if not b:
                        continue
                    _, L = min(options, key=lambda item: item[0][0])
                    best = min((L[:i]+L[i+1:] for i in range(t)), key=charge)
                    U = frozenset.union(*best)
                    for I in rows:
                        assert len((I & U)-Z) >= prices[I]-a+(2*b+t-1)//t
                        checked += 1
    return checked


def installation():
    # Isolates supply capacity in a marked host. The contact attaining
    # extra reserve is allowed to overlap every other colour.
    G = graph(9, [(0, 1), (1, 2), (2, 0)])
    c = cap(G)
    rows = [{3, 4}, {4, 5}, {6, 7}]
    extra = {3, 4, 5, 6}
    bans = conflicts(G)
    S = [A for A in subs(G) if safe(A, bans)]
    price = lambda I: c-max(len(A) for A in S if not A & I)
    assert min(map(price, rows)) == 2 and price(extra) == 4
    J = induced(G, set(G)-{4})
    for i, R in enumerate([rows[j] for j in (0, 1, 0, 1, 2)]+[extra]*2):
        v = len(G)+i
        J[v] = set()
        for x in R & set(J):
            edge(J, v, x)
    for i in range(5):
        edge(J, len(G)+i, len(G)+(i+1) % 5)
    assert cap(J) <= c and len(J)-len(G) == 6
    return c, cap(J)


def control():
    h = 10
    G = graph(11, [])
    for i in range(5):
        x = i+5
        edge(G, h, x)
        edge(G, x, 5+(i+1) % 5)
        edge(G, i, x)
        edge(G, i, 5+(i+2) % 5)
    assert cap(G) == 6
    assert cap(induced(G, set(range(5)))) == 5
    count = 0
    for P, excluded in product(subs(range(5)), range(5)):
        parent, used = {}, set()
        shifted = set()
        if len(P) < 5:
            j = excluded
            while j in P:
                shifted.add(j)
                j = (j+2) % 5
        for i in P:
            y = 5+((i+2) % 5 if i in shifted else i)
            p = (i-2) % 5 if len(P) == 5 and i == excluded else h
            assert y in G[i] & G[p] and y not in used
            assert (p == h) == (y != excluded+5)
            used.add(y)
            parent[i] = p
        assert all(p == h or parent[p] == h for p in parent.values())
        count += 1
    return count


if __name__ == "__main__":
    print("bank inequalities", banks())
    print("host and recovered caps", installation())
    print("extension and exclusion checks", control())
