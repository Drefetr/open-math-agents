"""Finite regressions for AdaptiveExchanges.md."""
from itertools import product
from cut_rewiring import edge, conflicts, powers


def control(extra=False):
    # Named base points 0,1,2,3 and their leaves 4,...,7.
    s = set(range(8))
    o = set(range(8, 13))
    graph = {edge(0, 1), edge(2, 3)}
    for i in range(4):
        graph.update([edge(i, i+4), edge(i, i+8), edge(i+4, i+8)])
    for t in (8, 9):
        graph.update([edge(t, 2), edge(t, 3)])
    graph.update(edge(12, i) for i in [0, 1, 10, 11])
    if extra:
        # Use one actual terminal triangle instead of two bare prohibitions.
        graph.add(edge(10, 11))
    return s, o, graph


def test(s, o, graph, pair):
    bad = conflicts(s | o, graph)
    safe = lambda a: not any(e <= a for e in bad)
    assert safe(s) and all(len(e & s) == 2 for e in bad if e & s and e & o)
    assert all(safe({j for j in s | o if edge(i, j) in graph}) for i in s | o)
    base, t = set(pair), set(pair.values())
    assert safe(t)
    cand = o-t
    choices = powers(base)
    reps = lambda a: frozenset(pair[i] for i in a)
    links = {x: [e-{x} for e in bad if x in e and e-{x} <= base] for x in o}
    covers = {x: [a for a in choices if all(a & e for e in links[x])] for x in o}
    minimal = {x: [a for a in covers[x] if not any(b < a for b in covers[x])] for x in o}
    plans = {}
    counts = [0, 0, 0, 0]
    for x in cand:
        plans[x] = [a for a in choices if safe((base-a) | reps(a) | {x})]
        for a in choices:
            counts[0] += 1
            assert (a in plans[x]) == (a in covers[x] and
                    all(a in covers[pair[i]] for i in a) and safe(reps(a) | {x}))
        best = len(base)+1
        for system in product(*(minimal[pair[i]] for i in sorted(base))):
            reach = {i: set(a) | {i} for i, a in zip(sorted(base), system)}
            for k in sorted(base):
                for i in base:
                    if k in reach[i]:
                        reach[i].update(reach[k])
            for start in covers[x]:
                w = set().union(*(reach[i] for i in start))
                ok = all(edge(x, u) not in bad for i in start for u in reps(reach[i]))
                for i, j in product(start, repeat=2):
                    for u, v in product(reps(reach[i]), reps(reach[j])):
                        if len({x, u, v}) == 3 and frozenset([x, u, v]) in bad:
                            ok = False
                            counts[3] += 1
                assert ok == (w in plans[x])
                counts[1] += 1
                if ok:
                    best = min(best, len(w))
        assert best == min(map(len, plans[x]), default=len(base)+1)
    for group in powers(cand):
        if not all(edge(x, y) not in graph for x in group for y in group):
            continue
        for rows in product(*(plans[x] for x in sorted(group))):
            if any(edge(y, v) in graph for x, row in zip(sorted(group), rows)
                   for y in group-{x} for v in reps(row)):
                continue
            w = set().union(*rows)
            assert safe((base-w) | reps(w) | group)
            counts[2] += len(group) >= 2
    return plans, counts


if __name__ == '__main__':
    s, o, g = control()
    bad = conflicts(s | o, g)
    assert max(len(a) for a in powers(s | o) if not any(e <= a for e in bad)) == 8
    pair = {i: i+8 for i in range(4)}
    direct, a = test(s, o, g, pair)
    assert not direct[12]
    alternative, b = test(s, o, g, {i+4: i+8 for i in range(4)})
    assert alternative[12]
    # The owner edge in the triangle variant is supported by the outsider.
    c = test(*control(True), pair)[1]
    d = test(s, o, g, {0: 8, 1: 9})[1]
    totals = tuple(map(sum, zip(a, b, c, d)))
    assert all(totals)
    print("Plan, closure, union and terminal triangle tests:", totals)
