"""Finite checks of ExteriorProfiles. Uses frozen original cliques."""
from collections import Counter
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts


def price(bad, shore, rows):
    return min(len(d) for d in powers(shore)
               if not any(q <= (shore-d) | rows for q in bad))


def columns(bad, shore, rows):
    return Counter(col for v in shore
                   if (col := frozenset(x for x in rows if edge(x, v) in bad)))


def reconstruction():
    # Tight trade. All proper union counts agree on the two parities.
    for size in range(2, 7):
        rows = frozenset(range(size))
        left, right = [[s for s in powers(rows) if s and len(s) % 2 == p]
                       for p in (0, 1)]
        for b in powers(rows):
            delta = sum(bool(b & s) for s in left)-sum(bool(b & s) for s in right)
            assert abs(delta) == int(b == rows)
            if len(b) == 1:
                assert sum(bool(b & s) for s in left) == 2**(size-2)

    rows = set('xyz')
    f, g = set('abcd'), set('efgh')
    graph = {edge(i, j) for side in ['abcd', 'hegf']
             for i, col in zip(side, ['xyz', 'x', 'y', 'z']) for j in col}
    bad = conflicts(f | g | rows, graph)
    assert columns(bad, f, rows) == columns(bad, g, rows)
    for b in powers(rows):
        assert price(bad, f, b) == price(bad, g, b) == len(b)+bool(b)
        for x in b:
            assert any(col & b == {x} for col in columns(bad, f, rows))
    # The bonus row produces one unit though all prices agree.
    bad = {edge(x, i) for x in rows for i in 'ae'}
    b, x = set('xy'), set('x')
    assert price(bad, g, x)-price(bad, f, b)+len(b-x) == 1


def triangle_control():
    rows, f, g = set('xy'), set('abcd'), set('uv')
    graph = {edge(i, j) for tri in ['xab', 'ycd'] for i, j in combinations(tri, 2)}
    graph |= {edge('x', 'u'), edge('y', 'v')}
    bad = conflicts(rows | f | g, graph)
    assert not columns(bad, f, rows) and len(columns(bad, g, rows)) == 2
    for b in powers(rows):
        assert price(bad, f, b) == price(bad, g, b) == len(b)


def sampling():
    layers = range(10)
    active = [{i, (i+1) % 10} for i in layers]
    samples = list(combinations(layers, 2))
    counts = [sum(a.isdisjoint(j) for a in active) for j in samples]
    assert sum(counts)*2 >= len(active)*len(samples)
    # Several simultaneous triangle records per candidate with shared
    # alternatives. Greedy exclusion uses the complete contact sets.
    contacts = [{(i, t) for i in a for t in range(2)} for a in active]
    used = set()
    kept = []
    for x, pts in enumerate(contacts):
        if pts.isdisjoint(used):
            kept.append(x)
            used.update(pts)
    assert len(kept) == 5 and len(used) == 20
    edges = {edge(x, p) for x, pts in enumerate(contacts) for p in pts}
    edges |= {edge((i, 0), (i, 1)) for i in layers}
    bad = conflicts(set(layers) | used, edges)
    assert all(frozenset({x, (i, 0), (i, 1)}) in bad
               for x in kept for i in active[x])


def free_pairs():
    i, t, w = {0, 1, 2}, {3, 4, 5, 6, 7}, {8, 9, 10}
    g = {edge(*pair) for pair in [(0, 3), (0, 4), (0, 5), (4, 5),
                                  (1, 6), (2, 7), (1, 8), (6, 9),
                                  (2, 9), (7, 10)]}
    bad = conflicts(i | t | w, g)
    assert price(bad, t, {0}) == 2
    live = t-{3, 4, 5}
    assert max(price(bad, live, {x}) for x in i) == 1
    pairs = [(1, 6), (2, 7)]
    ok = lambda a: not any(q <= a for q in bad)
    assert all(ok(set(p)) for p in product(*pairs))
    aux = {e for e in g if e <= w}
    for a, b in pairs:
        left = {x for x in w if edge(a, x) in g}
        right = {x for x in w if edge(b, x) in g}
        assert not left & right
        aux.update(edge(x, y) for x in left for y in right)
    assert aux == {edge(8, 9), edge(9, 10)}
    for y in powers(w):
        if not any(e <= y for e in aux):
            reps = {next(v for v in pair if all(edge(x, v) not in g for x in y))
                    for pair in pairs}
            assert ok(y | reps)


if __name__ == '__main__':
    free_pairs()
    reconstruction()
    triangle_control()
    sampling()
    print("Profile inversion, private points, bonus, triangle control, sampling and free pairs passed")
