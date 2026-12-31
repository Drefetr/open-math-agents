"""Exact finite checks for ReservedCopies.md. Uses only small controls."""
from collections import defaultdict
from fractions import Fraction
from math import comb
from itertools import combinations
from cut_rewiring import conflicts, edge, maxima, powers, rank, safe


def doubled(vertices, graph, labels):
    fibres = {v: [(v, 0)] + ([(v, 1)] if v in labels else []) for v in vertices}
    return ({x for f in fibres.values() for x in f},
            {edge(x, y) for a, b in graph if {a, b} <= vertices
             for x in fibres[a] for y in fibres[b]})


def control(connected, lost=False):
    old = set(range(8))
    z, labels = {6, 7}, {0, 3}
    triangles = [{0, 1, 2}, {3, 4, 5}]
    graph = {edge(a, b) for t in triangles for a, b in combinations(t, 2)}
    if connected:
        graph.add(edge(0, 3))
    if lost:
        # 3 now tips the pair instead. The only blocker on the core
        # for 0 is a bare vertex that the preliminary deletion consumes.
        graph -= {edge(0, 1), edge(0, 2)}
        graph |= {edge(3, 1), edge(3, 2), edge(0, 6)}
    # The opening removes vertex 8. The smaller template is one edge.
    cap = rank(old | {8}, graph | {edge(7, 8)})
    assert cap == 6
    assert 1+len(z)+1-2 == len(labels)
    cores = [{1, 2, 4, 5, i} for i in z]
    bad = conflicts(old, graph)
    valid = all(t in bad and t-labels <= a-z for t in triangles for a in cores)
    assert valid == (not lost)
    if valid and connected:
        for s in maxima(old, graph):
            d = cap-len(s)
            for a in cores:
                if len(a-s) <= d:
                    assert len(a-s) >= 1-len(z & s)+len(s & labels)
            assert len(s & labels) < d+len(s & z)  # includes uncovered sets
    v, e = doubled(old-z, graph, labels)
    for selection in safe(v, e):
        projected = {x for x, _ in selection}
        assert not any(t <= projected for t in bad)
        assert len(selection) <= len(projected)+len(projected & labels)
    v |= {10, 11}
    e.add(edge(10, 11))
    assert len(v) == len(old)+2
    return rank(v, e)


def adaptive():
    # Each choice excludes records that intersect its reserved points on
    # either core. Count the exact probabilities along all histories.
    records = {i: (frozenset({i//2}), frozenset({(i+1)//2})) for i in range(10)}
    distribution = defaultdict(Fraction)
    p, floor = 3, 4
    def visit(choices, weight):
        if len(choices) == p:
            distribution[choices] += weight
            return
        options = [i for i in records if all(records[i][j].isdisjoint(records[u][j])
                   for j in (0, 1) for u in choices)]
        assert len(options) >= floor
        for i in options:
            visit(choices | {i}, weight/len(options))
    visit(frozenset(), Fraction(1))
    assert sum(distribution.values()) == 1
    assert len(set(distribution.values())) > 1
    for d in powers(set(range(6))):
        for j in range(1, p+1):
            actual = sum(w for sample, w in distribution.items() if len(sample & d) >= j)
            assert actual <= comb(p, j)*Fraction(len(d), floor)**j


if __name__ == '__main__':
    assert control(True) == 6
    assert control(False) == 7  # an uncovered maximum escapes
    assert control(True, True) == 7  # deleting the last blocker permits an excess
    adaptive()
    print("Reserved copies, projection, uncovered excess and adaptive sampling passed")
