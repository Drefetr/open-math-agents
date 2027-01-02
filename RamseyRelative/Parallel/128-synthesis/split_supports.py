"""Regression checks for SplitSupports.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, rank


def check_stripping():
    # All four-point old graphs with two independent owners having fixed links.
    # Sites 0,1 belong to owner 4 and 2,3 to owner 5 (offset site labels by 6).
    w = set(range(4))
    owners = {4, 5}
    sites = set(range(6, 10))
    links = {4: {0, 1, 2}, 5: {1, 2, 3}}
    owner = {s: 4 + (s-6)//2 for s in sites}
    template = {edge(6, 7), edge(8, 9), edge(7, 8)}
    offers = [[None] + [s for s in sites if v in links[owner[s]]] for v in range(4)]
    pairs = list(combinations(w, 2))
    count = mixed = 0
    for mask in range(1 << len(pairs)):
        old = {edge(*p) for j, p in enumerate(pairs) if mask >> j & 1}
        if any(all(edge(*p) in old for p in combinations(u, 2))
               for u in [w, *links.values()]):
            continue
        persistent = {p for p in old if any(all(edge(v, z) in old for v in p)
                                             for z in w-p)}
        exposed = {p for p in old-persistent if any(p <= links[x] for x in owners)}
        for draw in product(*offers):
            raw = {edge(v, s) for v, s in enumerate(draw) if s is not None}
            kept = set()
            for s in sites:
                row = {v for v in w if draw[v] == s}
                internal = {p for p in old if p <= row}
                for v in row:
                    incident = {p for p in internal if v in p}
                    if not incident or incident & persistent:
                        kept.add(edge(v, s))
            before = conflicts(w | sites, old | template | raw)
            after = conflicts(w | sites, old | template | kept)
            assert all(any(q <= p for q in after) for p in before)
            for p in exposed - after:
                a, b = p
                s = draw[a]
                assert s is not None and s == draw[b]
                assert all(any(v in q and q <= links[owner[s]] for q in persistent)
                           for v in p)
                mixed += 1
            count += 1
    assert not mixed
    print(count, 'allocations,', mixed, 'surviving exposed edges')


def joint():
    # Row path 0-1-2-3, with distinct persistent tips 4,5 at the ends.
    # Both owners see this path and two isolated contacts 6,7.
    from fractions import Fraction
    old = {edge(i, i+1) for i in range(3)}
    old.update({edge(0, 4), edge(1, 4), edge(2, 5), edge(3, 5)})
    points = [0, 1, 2, 3, 6, 7]
    sites = {8, 9, 10, 11}
    selected = {8, 10}
    total = hits = 0
    for draw in product([None, *sites], repeat=len(points)):
        total += 1
        if draw[1] != draw[2] or draw[1] not in sites-selected:
            continue
        if selected.intersection(draw[4:]):
            continue
        hits += 1
        if len(set(draw[:4])) == 1:
            # Every path vertex has a persistent partner, so all four stay.
            out = old | {edge(8, 9), edge(10, 11)}
            out.update(edge(v, s) for v, s in zip(points, draw) if s is not None)
            bad = conflicts(set(range(12)), out)
            assert edge(1, 2) not in bad
            assert not any(p <= selected | {1, 2, 6, 7} for p in bad)
    cost = Fraction(2, 25) * Fraction(4, 5)**4
    assert 0 < Fraction(hits, total) < cost
    print('Joint necessary event', Fraction(hits, total), 'bounded by', cost)


def control():
    # Two parallel directed index edges give the same payment as a cycle.
    w = set(range(6))
    old = {edge(0, 1), edge(1, 2), edge(3, 4), edge(4, 5)}
    links = {6: {0, 1, 4, 5}, 7: {1, 2, 3, 4}}
    full = old | {edge(x, v) for x in links for v in links[x]}
    assert rank(w | set(links), full) == 6 and rank(w, old) == 4
    sites = set(range(8, 12))
    offers = [[None] + [s for s in sites if v in links[6+(s-8)//2]] for v in range(6)]
    for draw in product(*offers):
        out = old | {edge(8, 9), edge(10, 11)}
        out.update(edge(v, s) for v, s in enumerate(draw) if s is not None)
        bad = conflicts(w | sites, out)
        for path in ({0, 1, 2}, {3, 4, 5}):
            assert any(p <= path for p in bad)
    square = {edge(i, (i+1) % 4) for i in range(4)}
    pentagon = {edge(i, (i+1) % 5) for i in range(5)}
    assert rank(set(range(4)), square) == rank(set(range(5)), pentagon) == 2
    print('Path and square payments verified')


if __name__ == '__main__':
    check_stripping()
    joint()
    control()
