"""Finite controls for LocalLabelCosts.md. Run with assertions enabled."""
from itertools import combinations
from math import comb, factorial
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def localized(marked):
    old, w, sites = set(range(7)), set(range(4)), {7, 8, 9}
    matches = [(5, 7, 10), (6, 9, 11)]
    q = {edge(7, 8), edge(8, 9)}
    g = {edge(4, i) for i in w} | {edge(5+i//2, i) for i in w}
    if marked:
        g |= {edge(0, 1), edge(2, 3)}
    rows = {}
    cost = 0
    for v in sites:
        local = [x for x, y, _ in matches if y in nb(q, v) | {v}]
        cost += len(local)
        rows[v] = (nb(g, 4) & w) - set().union(*(nb(g, x) for x in local))
    assert cost == sum(1+len(nb(q, y)) for _, y, _ in matches)
    assert rows == {7: {2, 3}, 8: set(), 9: {0, 1}}
    out = g | q | {edge(v, i) for v in sites for i in rows[v]}
    for x, y, z in matches:
        out.add(edge(x, y))
        out.update(edge(z, i) for i in nb(g, x) | nb(q, y))
    all_v = set(range(12))
    bad = conflicts(all_v, out)
    assert conflicts(old, g) | q <= bad
    assert not any(all(edge(*p) in out for p in combinations(t, 2))
                   for t in combinations(all_v, 4))
    for x, y, z in matches:
        assert edge(x, y) in bad and edge(z, 8) in bad
    # Ignoring either local exclusion destroys a required bare edge.
    assert edge(5, 7) not in conflicts(all_v, out | {edge(7, 0)})
    assert edge(10, 8) not in conflicts(all_v, out | {edge(8, 0)})
    valid = set(safe(old, g))
    cases = set()
    for sel in safe(all_v, out):
        u, actual = sel & old, sel & sites
        j = actual
        for x, y, z in matches:
            if z in sel:
                if x in u:
                    j = j | {y}
                else:
                    u = u | {x}
        assert u in valid and not any(e <= j for e in q)
        assert len(sel) == len(u)+len(j)
        for v in actual:
            assert not any(4 in c and c-{4} <= rows[v] & u
                           for c in conflicts(old, g))
        cases.add((len(u-sel), len(j-actual)))
    assert {(2, 0), (1, 1), (0, 2)} <= cases


def counts():
    for d in range(2, 10):
        for length in range(1, 8):
            requests = sum(comb((d-1)*length, i) for i in range(d))
            assert requests <= (3*length)**(d-1)
    q = {edge(i, (i+1) % 7) for i in range(7)}
    for labels in powers(range(7)):
        if any(e <= labels for e in q):
            continue
        h = [len(labels & (nb(q, v) | {v})) for v in range(7)]
        assert sum(h) == 3*len(labels)
        for j in range(1, 8):
            weights = [1+2*x+j*4 for x in h]
            total = 0
            for group in combinations(range(7), j):
                term = 1
                for v in group:
                    term *= weights[v]
                total += term
            assert total*factorial(j) <= sum(weights)**j


if __name__ == "__main__":
    localized(False)
    localized(True)
    counts()
    print("Local rows, decoded choices, negative controls and sums passed.")
