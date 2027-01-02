"""Finite checks of ForcedRows.md, using original vertex labels as single sites."""
from itertools import product
import networkx as nx
from cut_rewiring import edge, powers, conflicts
from private_cuts import graph


def inside(edges, row):
    return {p for p in edges if p <= row}


def ends(edges):
    return set().union(*edges)


def local(link, demanded):
    active = link & demanded
    vertices = ends(active)
    oriented, bare = set(), set()
    for x in sorted(vertices):
        if x in oriented:
            continue
        points = {x}
        while True:
            omitted = ends(p for p in link if p & points) - points
            new = ends(p for p in active if p & omitted) - omitted
            if new <= points:
                break
            points.update(new)
        if inside(link, points) or any(p <= omitted for p in active):
            continue
        bare.update(points - oriented)
        oriented.update(points | (omitted & vertices))
    forced = vertices - oriented
    assert not any(p & bare for p in inside(link, forced | bare))
    assert all(p <= forced or p & bare for p in active)
    return forced, bare


def solve(exterior, rows, initially_bare=None, brute=False):
    roots = set(rows)
    w = ends(exterior) | set().union(*rows.values())
    assert not roots & w
    sites = {edge(i, x) for i in roots for x in rows[i]}
    original = exterior | sites
    marked = graph(w | roots, original)[2]
    initial = graph(w, exterior)[2]
    links = {i: inside(exterior, rows[i]) for i in roots}
    singles = {i: {x for x in rows[i] if edge(i, x) not in marked} for i in roots}
    if initially_bare is not None:
        singles = initially_bare
    bad = conflicts(w | roots, original) - (sites - marked)
    bad.update(edge(i, x) for i in roots for x in singles[i])
    history = [initial]
    while True:
        out = {i: local(links[i], history[-1]) for i in roots}
        more = set().union(*(inside(links[i], out[i][0]) for i in roots))
        if more <= history[-1]:
            break
        history.append(history[-1] | more)
    active = history[-1]
    minimal = exterior | {edge(i, x) for i, (m, b) in out.items()
                          for x in m | b | singles[i]}
    assert graph(w | roots, minimal)[2] & exterior == active

    def valid(f):
        blocked = conflicts(w | roots, f)
        return all(any(t <= p for t in blocked) for p in bad)

    assert valid(minimal)
    if brute:
        # Full single-row search, only for tiny inputs.
        possible = [graph(w | roots, exterior | s)[1] for s in powers(sites)
                    if valid(exterior | s)]
        assert graph(w | roots, minimal)[1] == set.intersection(*possible)
    labels = {x: x for x in w}
    reserved, doubles = set(), set()
    final = exterior.copy()
    for i in roots:
        u = ends(links[i] & active)
        induced = nx.Graph()
        induced.add_nodes_from(u)
        induced.add_edges_from(inside(links[i], u))
        if not singles[i] and not u:
            reserved.add(i)
        elif not singles[i] and nx.is_bipartite(induced):
            doubles.add(i)
            labels[i, 0] = labels[i, 1] = i
            final.add(edge((i, 0), (i, 1)))
            for x, bit in nx.bipartite.color(induced).items():
                final.add(edge((i, bit), x))
        else:
            labels[i] = i
            final.update(p for p in minimal if i in p)
    assert graph(set(labels), final)[2] & exterior == active
    blocked = conflicts(set(labels), final)
    for p in bad:
        preimages = [[x for x in labels if labels[x] == y] for y in p-reserved]
        assert all(any(t <= set(choice) for t in blocked) for choice in product(*preimages))
    assert all(edge((i, 0), (i, 1)) in blocked for i in doubles)
    return history, reserved, doubles


def path(*v):
    return {edge(x, y) for x, y in zip(v, v[1:])}


def support(base, demands):
    return base | {edge(('tip', p), x) for p in demands for x in p}


def main():
    # Mixed components, including conflicting orientations and omitted singletons.
    line = path(0, 1, 2, 3, 4, 5)
    chords = {edge(0, 4), edge(1, 5)}
    for d in powers(line):
        solve(support(line | chords, d), {'p': set(range(6))}, brute=True)
    for d in powers(path(0, 1, 2, 3)):
        solve(support(path(0, 1, 2, 3, 0), d),
              {'p': set(range(4)), 'q': {0, 3}}, brute=True)
    solve({edge(0, 1)}, {'p': {0, 1, 2}}, brute=True)
    solve({edge(0, 1)}, {'p': {0, 1, 2}}, {'p': set()}, brute=True)
    pentagon = path(0, 1, 2, 3, 4, 0)
    demands = pentagon | path(5, 6, 7, 8)
    for q in [1, 7]:
        rows = {'p': set(range(9)), **{i+10: {5, 8} for i in range(q)}}
        h, e, b = solve(support(demands | {edge(5, 8)}, demands), rows)
        assert len(h) == 1 and e == set(rows)-{'p'} and not b
    # A forced seven-cycle activates its chord, forcing the other root.
    cycle = path(0, 6, 7, 1, 8, 9, 10, 0)
    base = cycle | line | chords
    h, e, b = solve(support(base, cycle | (line-{edge(0, 1)})),
                    {'p': ends(cycle), 'q': set(range(6))})
    assert h[1]-h[0] == {edge(0, 1)} and h[2]-h[1] == chords
    assert len(h) == 3 and not e and not b
    print("42 least-triangle comparisons, simultaneous projections, width and propagation passed.")


if __name__ == '__main__':
    main()
