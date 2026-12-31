"""Local controls for TriangleChoices.md. No first-failure assumption."""
from itertools import product
from cut_rewiring import conflicts, edge, powers, rank


def rotations(join):
    seed = {14}
    centres = {0, 7}
    vertices = set(range(16))
    graph = {edge(14, 15)}
    if join:
        graph.update({edge(0, 7), edge(0, 15), edge(7, 15)})
    groups = []
    for i in sorted(centres):
        left = {i+1, i+2, i+3}
        right = {i+4, i+5, i+6}
        graph.update(edge(i, x) for x in left | right)
        graph.update(edge(x, y) for x in left for y in right)
        groups.append({i, i+1, i+4})

    def forbidden(domain):
        return conflicts(domain, {f for f in graph if f <= domain})

    bad = forbidden(vertices)

    def available(q):
        assert not any(f <= q for f in bad)
        return {x for x in vertices-q if not any(f <= q | {x} for f in bad)}

    assert available(seed | centres) == vertices-seed-centres-{15}
    board = set.union(*groups)
    for x in powers(board):
        assert (not any(f <= seed | x for f in bad)) == all(
            len(g & x) <= 2 for g in groups)
    for signs in product((1, 4), repeat=2):
        pivots = {i+s for i, s in zip(sorted(centres), signs)}
        pairs = board-pivots
        for j in powers(pivots):
            q = seed | j
            w = available(q)
            assert vertices-seed-j-{15} == w
            assert not any(f <= seed | pairs for f in forbidden(vertices-j))
            for x in powers(pairs):
                assert (not any(f <= q | x for f in bad)) == all(
                    not g <= x | j for g in groups)
            local = forbidden(w)
            assert {f for f in local if f <= pairs} == (
                {frozenset(centres)} if join else set())


def projection():
    # A diamond. The exterior tip alone blocks the two endpoints jointly.
    diamond = {edge(0, 1), edge(0, 2), edge(1, 2), edge(1, 3), edge(2, 3)}
    diamond.add(edge(0, 4))  # A bare leaf blocks the centre, T = {3, 4}.
    assert rank(set(range(5)), diamond) == 3
    bad = conflicts(set(range(5)), diamond)
    assert all(not any(f <= {i, 3, 4} for f in bad) for i in (1, 2))
    assert {1, 2, 3} in bad
    for d in powers({1, 2}):
        assert len({3} if d else set()) >= len(d)-1

    # Every corner has its own exterior pair. Its edge has a second
    # tip outside the board so the six points survive intrinsically.
    board = {0, 1, 2}
    graph = {edge(0, 1), edge(1, 2), edge(2, 0)}
    outside = set(range(3, 9))
    for i in board:
        a, b = 3+2*i, 4+2*i
        graph.update({edge(i, a), edge(i, b), edge(a, b),
                      edge(9+i, a), edge(9+i, b)})
    # Restrict the ambient cap test to the board and the selected points.
    bad = conflicts(set(range(12)), graph)
    assert not any(f <= outside for f in conflicts(
        set(range(3, 12)), {e for e in graph if e.isdisjoint(board)}))
    assert max(len(x) for x in powers(board | outside)
               if not any(f <= x for f in bad)) == len(outside)
    records = [[f-{i} for f in bad if i in f and f-{i} <= outside]
               for i in sorted(board)]
    assert all(len(row) == 1 for row in records)
    for choices in product(*(row[0] for row in records)):
        for d in powers(board):
            assert 3*len({choices[i] for i in d}) >= len(d)
            if len(d) <= 2:
                assert len({choices[i] for i in d}) >= len(d)

    # Two disjoint triangles with a shared bare blocker per column.
    groups = [{0, 1, 2}, {3, 4, 5}]
    graph = {edge(i, j) for g in groups for i in g for j in g if i < j}
    graph.update(edge(i, 6+i % 3) for i in range(6))
    h = rank(set(range(9)), graph)-3
    assert h == 2  # Keep two columns in each triangle and one blocker.
    for d in powers(set(range(6))):
        z = {i % 3 for i in d}
        assert len(z) >= sum(bool(g & d) for g in groups)-h
        assert 3*len(z) >= len(d)-3*h


if __name__ == "__main__":
    rotations(False)
    rotations(True)
    projection()
    print("Triangle choices, intrinsic supports and projected loads passed.")
