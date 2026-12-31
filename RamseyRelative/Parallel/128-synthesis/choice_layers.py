"""Finite controls for ChoiceLayers.md, using only original conflicts."""
from fractions import Fraction as F
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers


def partition():
    # Exact solution of (2L I - A^t)w = 2L 1, including asymmetric arcs.
    a = [[0, F(1, 3), 1, 0], [F(1, 5), 0, 0, 1],
         [1, 0, 0, F(1, 2)], [0, 1, F(1, 7), 0]]
    n = len(a)
    indices = range(n)
    L = 2
    m = [[F(2*L*(i == j)-a[j][i]) for j in indices]+[F(2*L)]
         for i in indices]
    for i in indices:
        m[i] = [x/m[i][i] for x in m[i]]
        for j in indices:
            if j != i:
                m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
    w = [row[-1] for row in m]
    assert min(w) > 0
    for i in indices:
        assert sum(w[j]*a[j][i] for j in indices) == 2*L*(w[i]-1)
    colors = [0]*n
    def cost(i, c):
        return sum(w[i]*a[i][j]+w[j]*a[j][i] for j in indices if colors[j] == c)
    while True:
        for i in indices:
            c = min(range(6*L), key=lambda c: cost(i, c))
            if cost(i, c) < cost(i, colors[i]):
                colors[i] = c
                break
        else:
            break
    for i in indices:
        assert sum(a[i][j] for j in indices if colors[i] == colors[j]) < F(1, 2)


def exchanges():
    groups = [{0, 1, 2}, {3, 4}]
    layer = set.union(*groups)
    g = {edge(x, y) for b in groups for x, y in combinations(b, 2)}
    # One bare blocker shared between groups. A triangle record at each
    # corner has two possible payments. The bases overlap on these records.
    g.update({edge(0, 5), edge(3, 5)})
    for x in layer:
        a = 6+4*x
        g.update({edge(x, a), edge(x, a+1), edge(a, a+1),
                  edge(x, a+2), edge(x, a+3)})
    vertices = set(range(26))
    bad = conflicts(vertices, g)
    def ok(s):
        return not any(f <= s for f in bad)
    for omit in (2, 3):
        t = vertices-layer-{6+4*x+omit for x in layer}
        assert ok(t)
        shadows = [{y for y in t if any(edge(x, y) in g for x in b)}
                   for b in groups]
        assert shadows[0] & shadows[1] == {5}
        for i, b in enumerate(groups):
            for x in b:
                records = [f-{x} for f in bad if x in f and f-{x} <= t]
                assert sum(map(len, records)) == len(set().union(*records))
                assert sum(r.isdisjoint(shadows[1-i]) for r in records)*2 > len(records)
        traces = []
        for pattern in product(*[[None]+sorted(b) for b in groups]):
            free = {i for i, x in enumerate(pattern) if x is not None}
            chosen = set().union(*(groups[i]-{pattern[i]} for i in free))
            d = set().union(*(shadows[i] for i in free))
            for u in powers(layer):
                assert ok((t-d)|u) == all(
                    (u & b < b if i in free else not u & b)
                    for i, b in enumerate(groups))
            rows = [f & t for f in bad if f <= t | chosen]
            assert all(row and row <= d for row in rows)
            hits = {frozenset(p) for p in product(*rows)}
            for r in hits:
                if any(v < r for v in hits):
                    continue
                initial = (t-r) | chosen
                assert ok(initial) and 2*len(free) <= len(r) <= len(d)
                # Single-point exclusion proves the traces for every extension.
                assert all(not ok(initial | {x}) for x in (t | layer)-initial)
                for old, z in traces:
                    assert len(r ^ z) >= 2*len(free ^ old)
                traces.append((free, r))
        print("Minimal exchanges checked:", len(traces))


if __name__ == "__main__":
    partition()
    exchanges()

def compensation():
    # Each corner and its two base neighbours form a path with one
    # outside entrant. Three disjoint paths bound the rank by six.
    graph = {edge(0, 1), edge(1, 2), edge(0, 2)}
    for x in range(3):
        graph.update({edge(3+x, x), edge(x, 6+x), edge(6+x, 9+x)})
    bad = conflicts(set(range(12)), graph)
    base = set(range(3, 9))
    for chosen in combinations(range(3), 2):
        r = {3+x for x in chosen} | {6+x for x in chosen}
        for entrants in powers({9+x for x in chosen}):
            s = (base-r) | set(chosen) | entrants
            assert not any(f <= s for f in bad)
            b = 6-len(s)
            arcs = [list(product(f & r, (f & s)-base)) for f in bad if f <= r | s]
            for projection in product(*arcs):
                for u in powers(r):
                    assert len({y for x, y in projection if x in u}) >= len(u)-b
                assert len({y for x, y in projection if y in entrants}) >= len(r)-2-b


if __name__ == "__main__":
    compensation()
    print("Projected compensation checks passed.")
