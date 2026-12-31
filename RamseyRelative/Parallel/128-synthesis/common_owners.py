"""Finite checks for CommonOwners.md, with witnesses frozen."""
from itertools import product
from fractions import Fraction
from cut_rewiring import conflicts, edge, powers, rank


def cube():
    eps = Fraction(1, 16)
    indices = set(range(9))
    bad = [x for x in powers(indices) if {0, 1} <= x and len(x & {2, 3, 4, 5}) % 2]
    free = indices.copy()
    density = Fraction(len(bad), 2**len(free))
    while True:
        for j in powers(free):
            if not 1 <= len(j) <= 3:
                continue
            counts = [(sum(x & j == y for x in bad), y) for y in powers(j)]
            n, y = max(counts, key=lambda p: p[0])
            if n * 2**len(j) > (1+eps)*len(bad):
                free -= j
                bad = [x for x in bad if x & j == y]
                old, density = density, Fraction(len(bad), 2**len(free))
                assert density > old*(1+eps)
                break
            assert all(Fraction(z, len(bad)) >= Fraction(1, 2**len(j))-eps
                       for z, _ in counts)
        else:
            break
    assert free == indices-{0, 1}


def switches():
    # A candidate sees both endpoints of a marked pair.
    graph = {edge(*e) for e in [(0, 2), (0, 3), (2, 3), (0, 4),
                                 (2, 4), (1, 5), (1, 6), (5, 7)]}
    bad = conflicts(set(range(8)), graph)
    pairs = [(0, 2), (1, 5)]
    w = {4, 6, 7}
    aux = {e for e in graph if e <= w}
    for i, t in pairs:
        a = {x for x in w if edge(i, x) in bad}
        b = {x for x in w if edge(t, x) in graph}
        assert not a & b
        aux.update(edge(x, y) for x in a for y in b)
    assert aux == {edge(6, 7)}
    for choice in product(*pairs):
        assert not any(f <= set(choice) for f in bad)
    for y in powers(w):
        if any(e <= y for e in aux):
            continue
        chosen = {t if any(edge(i, x) in bad for x in y) else i for i, t in pairs}
        assert not any(f <= chosen | y for f in bad)
        if 4 in y:
            assert 0 in chosen and edge(0, 4) in graph


def charges():
    owners, t = {0, 1, 2, 3}, set(range(4, 9))
    assigned = {4: 0, 5: 1, 6: 2, 7: 2, 8: 0}
    extra = [(3, {4, 5}), (3, {6}), (1, {7, 8})]
    g = {edge(u, i) for u, i in assigned.items()}
    for i, pts in extra:
        g.update(edge(i, u) for u in pts)
        if len(pts) == 2:
            g.add(frozenset(pts))
    bad = conflicts(owners | t, g)
    assert all(edge(u, i) in bad for u, i in assigned.items())
    assert all(pts | {i} in bad for i, pts in extra)
    cap = rank(owners | t, g)
    overall = 0
    for x in powers(owners):
        baseline = {u for u, i in assigned.items() if i in x}
        bonus = sum(i in x and not pts & baseline for i, pts in extra)
        overall += bonus
        def margin(r):
            cost = min(len(z) for z in powers(r)
                       if not any(f <= (r-z) | x for f in bad))
            return cost-len(x)-(cap-len(owners))-(cap-len(r))
        p = margin(t)
        assert p+len(x)+2*cap-len(owners)-len(t) >= len(baseline)+bonus
        assert all(margin(r) >= p-2*len(t-r) for r in powers(t))
    assert overall == 8


if __name__ == '__main__':
    cube()
    switches()
    charges()
    print("Conditional cube, marked switches, repeated charges and trace losses passed")
