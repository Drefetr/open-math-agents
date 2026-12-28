"""Exact checks for the switched terminal colourings in Obstruction.md."""

from itertools import combinations, product


def replay(cap):
    assert cap >= 15
    # Labels 2i and 2i+1 are the two literals. The root is 2*cap.
    sizes = [3 + (cap - 15 + i) // 5 for i in range(5)]
    assert sum(sizes) == cap and min(sizes) >= 3
    root = 2 * cap
    guards = iter(range(10, root))
    shore = [[x] + [next(guards) for _ in range(sizes[x // 2] - 1)]
             for x in range(10)]
    blocks = {(u, w) if u < w else (w, u) for i in range(0, 10, 2)
              for u in shore[i] for w in shore[i + 1]}
    red = {(i, i + 1) for i in range(0, 10, 2)}
    core = {(0, 2), (3, 4), (0, 5), (1, 6), (7, 8), (1, 9)}
    parallel = {(2, 6), (3, 7)}
    vertical = {(2, 3), (6, 7)}
    blue = core | parallel
    spokes = {(x, root) for x in range(10)}
    edges = blocks | blue | spokes

    def adjacency(es):
        rows = [0] * (root + 1)
        for x, y in es:
            assert x < y
            rows[x] |= 1 << y
            rows[y] |= 1 << x
        return rows

    def mask(vertices):
        return sum(1 << x for x in vertices)

    rows = adjacency(edges)
    marked = {(x, y) for x, y in edges if rows[x] & rows[y]}
    bare = edges - marked
    assert marked == red | blue | spokes and bare == blocks - red
    # Enumerate the actual triangles. Each contains the root, ruling out K4.
    triangles = {(x, y, z) for x, y, z in combinations(range(root + 1), 3)
                 if (x, y) in edges and (x, z) in edges and (y, z) in edges}
    assert triangles == {(x, y, root) for x, y in red | blue}

    def free(s, es):
        return all(not (s >> x & s >> y & 1) for x, y in es)

    # At fixed literal trace in a block, include all possible guards on
    # the chosen shore. With no literals either shore is possible.
    options = []
    for i in range(0, 10, 2):
        a, b = shore[i:i + 2]
        options.append([mask(a), mask(b), mask(a[1:]), mask(b[1:]), mask([i, i + 1])])
    candidates = [sum(choice) for choice in product(*options)]
    assert all(free(s, bare) for s in candidates)
    assert max(s.bit_count() for s in candidates) == cap
    assert max(s.bit_count() + 1 for s in candidates if free(s, red | blue)) == cap

    outcomes = []
    for r, b in [(red, blue), ((red - vertical) | parallel, core | vertical)]:
        assert not r & b and r | b == red | blue
        for old, new in [(red, r), (blue, b)]:
            assert list(map(int.bit_count, adjacency(old))) == list(map(int.bit_count, adjacency(new)))
        possible = [s for s in candidates if free(s, r)]
        maxima = [s for s in possible if s.bit_count() == cap]
        assert maxima and max(s.bit_count() for s in candidates if free(s, b)) == cap - 1
        # Every independent candidate neighbourhood lies in a tested superset.
        extends = any(all(a & s for s in maxima) for a in possible)
        if extends:
            assert free(mask([2, 3]), bare | r)
            assert all(mask([2, 3]) & s for s in maxima)
        # Both colours simultaneously would have to pass both spoke tests.
        assert not any(free(a, r) and free(1023 ^ a, b) for a in range(1024))
        outcomes.append((len(maxima), extends))
    assert outcomes == [(32, False), (16, True)]
    print(f'C={cap}, n={root + 1}, S={cap}, alpha=({cap},{cap - 1}), '
          f'red (#max, extends)={outcomes}, simultaneous=(False,False)')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to execute the assertions')
    for c in (15, 19, 20, 21):
        replay(c)
