"""Regression for the singleton return, using only local hypotheses."""
from itertools import combinations
from shared import (audit, build, edge, erase, independent, mask, members,
                    price, prune, safe)
from check import subsets


def host():
    g, A, B, H0, T, _, su, sx = build(21, True)
    t, q, j, k = members(T)
    for a in (t, j, k):
        for b in members(g[a] & (H0 | mask(2, 5))):
            erase(g, a, b)
        edge(g, a, 3)
        edge(g, a, 4)
    # Keep t-s supported at both ends by putting a pentagon through
    # the opposite endpoint and witness 16 in each endpoint link.
    for s in members(su | sx):
        for v, w in ((t, s), (s, t)):
            a = len(g)
            g.extend([0]*3)
            cycle = [w, 16, a, a+1, a+2]
            for b in cycle[2:]:
                edge(g, v, b)
            for b, c in zip(cycle[1:], cycle[2:] + cycle[:1]):
                edge(g, b, c)
            assert all(g[v] & mask(b) and g[b] & mask(c)
                       for b, c in zip(cycle, cycle[1:] + cycle[:1]))
    V = (1 << len(g))-1
    audit(g, V)
    assert safe(g, V, 63) and not g[1] & g[15]
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    jrow = price(g, 2, 3, (mask(1), mask(4)))
    krow = price(g, 4, 5, (mask(3), mask(0)))
    assert [m.bit_count() for m in (i, jrow, krow, i | jrow | krow, jrow | krow)] == [10, 9, 9, 20, 15]
    D = V & ~(jrow | krow)
    R = D & ~i
    assert T == D & g[0] & g[1] and T & g[3] & g[4] == T ^ mask(q)
    count = 0
    for r, c, s in ((1, 2, su), (0, 5, sx)):
        old = R & g[r]
        Z = old & g[c]
        assert T & g[c] == mask(q) and Z & g[t]
        for S in subsets(T):
            if not S & mask(q) or any(g[a] & Z for a in members(S)):
                continue
            W = sum(mask(b) for b in members(old) if g[b] & S)
            P = [(a, b) for a in members(T ^ S) for b in members(g[a] & W)]
            assert P == [(t, next(members(s)))]
            assert prune(g, D, P) == g and g[t] & g[P[0][1]] & D
            count += 1
    assert count == 8
    print("prices 10 9 9, J 3, both arms blocked on all", count, "cuts")
    return g, V, D, R, q


def check_return(g, V, D, R, q):
    E = D ^ mask(q)
    # Reuse labels w,u,x as sites in a separate adjacency array.
    rows = {4: g[3] & g[4] & E, 1: (g[1] & R) | mask(15), 0: g[0] & R}
    sites = mask(*rows)
    out = [row & E if mask(i) & E else 0 for i, row in enumerate(g)]
    for v, contacts in rows.items():
        assert independent(g, contacts)
        for b in members(contacts):
            edge(out, v, b)
    edge(out, 0, 1)
    domain = E | sites
    assert domain.bit_count() == D.bit_count()+2 == V.bit_count()-13
    assert audit(out, domain) == audit(g, E)
    assert all(independent(out, out[v]) for v in rows)
    cases = 0
    for I in subsets(sites):
        if not safe(out, domain, I):
            continue
        roots = I | mask(2, 3, 5)
        assert safe(g, V, roots)
        # Every new forbidden pair or triple would use at most two old points.
        for k in (1, 2):
            for labels in combinations(members(E), k):
                old = mask(*labels)
                if safe(out, domain, I | old):
                    assert safe(g, V, roots | old)
        cases += 1
    assert cases == 6
    print("net gain 2, all site edges bare, all", cases, "site sets restore")


if __name__ == "__main__":
    check_return(*host())
