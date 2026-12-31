"""Finite checks for FreeExchanges.md. No large-order search."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts


def allocations(t, links, selected, used):
    for x in t-selected.keys():
        for a, b in combinations(links[x], 2):
            if a & b or (a | b) & used:
                continue
            yield from allocations(t, links, {**selected, x: a | b}, used | a | b)
            # Different orders with the same reservations are harmless.
    if all(not any(not a & b and not (a | b) & used
                   for a, b in combinations(links[x], 2)) for x in t-selected.keys()):
        yield selected, used


def run(s, o, graph):
    bad = conflicts(s | o, graph)
    safe = lambda v: not any(e <= v for e in bad)
    assert safe(s) and all(len(e & s) == 2 for e in bad if e & s and e & o)
    assert all(safe({y for y in s | o if edge(x, y) in graph}) for x in s | o)
    links = {x: [e-{x} for e in bad if x in e and len(e & s) == 2] for x in o}
    subsets = powers(s)
    c = len(s)
    trials = flips = inserted = second = crossed = 0
    for t in powers(o):
        if not safe(t):
            continue
        assert max(len(a) for a in subsets if safe(t | a))+len(t) <= c
        d, candidates = c-len(t), o-t
        n = len(candidates)
        for selected, q in allocations(t, links, {}, frozenset()):
            trials += 1
            m = len(selected)
            assert (d+5*m)*((c+1)*n+2*c**3) >= n*n
            unchosen = t-selected.keys()
            choices = []
            for x in unchosen:
                live = [e for e in links[x] if not e & q]
                if live:
                    centres = set.intersection(*map(set, live))
                    assert centres
                    choices.append([(i, x) for i in centres])
            for reps in product(*choices):
                pair = dict(reps)
                assert len(pair) >= c-d-5*m
                for switched in powers(pair):
                    assert safe((pair.keys()-switched) | {pair[i] for i in switched})
                    flips += 1
                aux = {e for e in graph if e <= candidates}
                for i, x in pair.items():
                    a = {z for z in candidates if edge(i, z) in graph}
                    b = {z for z in candidates if edge(x, z) in graph}
                    assert not a & b
                    crossed += len(a)*len(b)
                    aux.update(edge(y, z) for y in a for z in b)
                for outside in powers(candidates):
                    if any(e <= outside for e in aux):
                        continue
                    picked = {x if any(edge(y, i) in graph for y in outside) else i
                              for i, x in pair.items()}
                    assert safe(picked | outside) and len(picked | outside) <= c
                    inserted += 1
            available = set(q)
            others = set(unchosen)
            u = 0
            for tri in bad:
                if len(tri & available) != 2 or len(tri & others) != 1:
                    continue
                others -= tri
                for group in selected.values():
                    if group & tri:
                        available -= group
                u += 1
            assert safe(available | others) and 9*u >= 3*m-d
            second += u
    return trials, flips, inserted, second, crossed


def board(rows):
    n = len(rows)
    s, o = set(range(2*n)), set(range(2*n, 3*n))
    graph = {edge(2*i, 2*i+1) for i in range(n)}
    for i, row in enumerate(rows):
        assert i in row
        for j in row:
            graph.update(edge(2*n+i, 2*j+k) for k in range(2))
    for i, j in combinations(range(n), 2):
        if (i-j) % 2 and not rows[i] & rows[j]:
            graph.add(edge(2*n+i, 2*n+j))
    return run(s, o, graph)


def stars():
    s, o = set(range(7)), set(range(7, 11))
    graph = {edge(i, (i+1) % 7) for i in s}
    for k, row in enumerate(({0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 0})):
        graph.update(edge(7+k, i) for i in row)
    graph.update([edge(7, 9), edge(8, 10)])
    return run(s, o, graph)


if __name__ == '__main__':
    results = [stars(), board([{0, 1}, {1}, {2}, {3}, {4}]),
               board([{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}])]
    totals = tuple(map(sum, zip(*results)))
    assert all(totals)
    print("Allocations, flips, insertions, second witnesses, crossed choices:", totals)
