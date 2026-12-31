"""Local graph checks for ForcedSupports.md. No Ramsey table is used."""
from itertools import combinations
from random import Random
from cut_rewiring import conflicts, edge, powers


def triangles(v, g):
    return {t for t in conflicts(v, g) if len(t) == 3}


def parts(nodes, adj):
    left = set(nodes)
    while left:
        group = {left.pop()}
        while True:
            more = set().union(*(e for e in adj if e & group)) - group
            if not more:
                break
            group |= more
        left -= group
        yield group


def solve(group, adj, positive, pins=frozenset()):
    # Small direct oracle for the local 2-CNF.
    for row in powers(group):
        if pins <= row and not any(e <= row for e in adj) and all(e & row for e in positive):
            return row
    return None


def compare(v, old, new, pins):
    assert pins <= new <= old
    bad = conflicts(v, new)
    assert all(any(d <= f for d in bad) for f in conflicts(v, old))


def output(b, u, g):
    v = b | u
    cross = {e for e in g if e & b and e & u}
    labels = {}
    active = set()
    for t in triangles(v, g):
        edges = {e for e in g if e <= t}
        if edges & cross:
            label, = edges - cross
            labels[frozenset(edges & cross)] = label
        else:
            active |= edges
    groups = list(parts(cross, labels))
    fixed = set()
    rounds = []
    while True:
        add = set()
        keep = set()
        for i, group in enumerate(groups):
            if i in fixed:
                continue
            adj = {e for e in labels if e <= group}
            row = solve(group, adj, {e for e in adj if labels[e] in active}) if adj else group
            if row is None:
                add.add(i)
            else:
                keep |= row
        if not add:
            break
        rounds.append(len(add))
        fixed |= add
        active |= {label for e, label in labels.items() if any(e <= groups[i] for i in add)}
    intact = set().union(*(groups[i] for i in fixed))
    h = (g-cross) | keep | intact
    compare(v, g, h, g-cross)
    assert all(not (t & b and t & u) or all(e in intact for e in cross if e <= t)
               for t in triangles(v, h))
    return h, rounds


def peel(v, g, pins, rng):
    ts = triangles(v, g)
    while True:
        moves = []
        for x in v:
            link = {t-{x} for t in ts if x in t}
            for group in parts(set().union(*link), link):
                adj = {e for e in link if e <= group}
                pos = {e for e in adj if any(e <= t and x not in t for t in ts)}
                row = solve(group, adj, pos, {y for y in group if edge(x, y) in pins})
                if row is not None:
                    moves.append((x, group-row, adj))
        if not moves:
            return ts, g
        x, drop, adj = rng.choice(moves)
        new = g-{edge(x, y) for y in drop}
        compare(v, g, new, pins)
        ts -= {e | {x} for e in adj}
        assert ts == triangles(v, new)
        g = new


def cycle_control(n):
    a = list(range(n))
    b = [0, 1] + list(range(n, 2*n-2))
    c = [2] + list(range(2*n-2, 3*n-3))
    pos = {edge(x, y) for row in (a, b, c) for x, y in zip(row, row[1:]+row[:1])}
    g = set(pos)
    for i, e in enumerate(pos-{edge(0, 1)}):
        g.update(edge(x, 4*n+i) for x in e)
    base = set().union(*g)
    g.update(edge(-1, x) for x in a+c)
    g.update(edge(-2, x) for x in b)
    h, rounds = output(base, {-1, -2}, g)
    assert rounds == [1, 1] and h == g


def survival_control():
    v = set(range(17))
    u = {16}
    g = {edge(a, b) for a, b in combinations(v, 2)
         if (a-b) % 17 in {1, 2, 4, 8, 9, 13, 15, 16}} - {edge(0, 2), edge(0, 9)}
    assert all(sum(e <= set(f) for e in g) < 6 for f in combinations(v, 4))
    p = edge(0, 1)
    ts = triangles(v, g)
    assert len(ts) == 62 and {f for f in ts if p <= f} == {p | u}
    h, rounds = output(v-u, u, g)
    assert rounds == [1] and h == g
    assert peel(v, h, {p}, Random(151))[0] == ts


def main():
    survival_control()
    rng = Random(151)
    for n in [5, 7]:
        cycle_control(n)
    totals = [0, 0, 0]
    v = set(range(9))
    for _ in range(900):
        g = {edge(a, b) for a, b in combinations(v, 2) if rng.random() < .44}
        if any(all(edge(x, y) in g for x, y in combinations(f, 2)) for f in combinations(v, 4)):
            continue
        b = set(range(rng.randrange(3, 9)))
        u = v-b
        gb = {e for e in g if e <= b}
        pins = {e for e in conflicts(b, gb) if len(e) == 2 and rng.randrange(2)}
        h, _ = output(b, u, g)
        t, new = peel(v, h, pins, rng)
        assert t == peel(v, h, pins, rng)[0]
        assert t <= peel(v, g, pins, rng)[0]
        totals[0] += 1
        totals[1] += len(triangles(v, g)-t)
        # A vertex cover of the surviving target triples must permit a return.
        # Use a virtual pivot with neighbourhood the endpoints of the pins,
        # only when those endpoints induce exactly the pinned edges.
        nbr = set().union(*pins)
        if not pins or {e for e in gb if e <= nbr} != pins:
            continue
        full = conflicts(v | {-1}, g | {edge(-1, w) for w in nbr})
        for cut in powers(u):
            if any(not f & cut and any(e <= f for e in pins) for f in t):
                continue
            residual = conflicts(v-cut, {e for e in new if not e & cut})
            assert all(any(d <= f for d in residual) for f in full if not f & cut)
            totals[2] += 1
    assert all(totals)
    print('Two propagation controls. Graphs, lost triangles, target cover checks:', totals)


if __name__ == '__main__':
    main()
