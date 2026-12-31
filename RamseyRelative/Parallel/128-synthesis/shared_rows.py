"""Finite checks for SharedRows.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import edge, powers, safe
from marked_depth import nb, marks


def maximal_independent(v, e):
    # Bron-Kerbosch on the complement, with a pivot.
    link = {i: v - nb(e, i) - {i} for i in v}

    def generate(p, x, s):
        if not p:
            if not x:
                yield s
            return
        pivot = max(p | x, key=lambda i: len(p & link[i]))
        for i in sorted(p - link[pivot]):
            yield from generate(p & link[i], x & link[i], s | {i})
            p = p - {i}
            x = x | {i}

    yield from generate(v, set(), set())


def template():
    m = 13
    v = set(range(m))
    e = {edge(i, (i+d) % m) for i in v for d in [1, 5]}
    assert not marks(v, e)
    for s in safe(v, e):
        if s:
            assert len(set().union(*(nb(e, i) for i in s))) > 2*len(s)
    # Verify every maximal pattern, including an extra root at any index.
    blocks = set(range(3*m))
    g = {edge(a, b) for a, b in combinations(blocks, 2)
         if a//m != b//m and edge(a % m, b % m) in e}
    assert not marks(blocks, g)
    count = 0
    for s in maximal_independent(blocks, g):
        if not s-v:
            continue
        for sizes in [(1, 1), (1, 2), (2, 3)]:
            b = m*max(sizes[i//m-1] for i in s-v)
            total = sum(sizes[i//m-1] for i in s-v) + min(sizes)*len(s & v)
            assert total + (min(sizes) if s & v else 0) <= b
        count += 1
    # A marked petal (edge with old tip) and a bare petal.
    old = v | {39, 40, 41, 42}
    base = {edge(i, j) for i, j in combinations([39, 40, 41], 2)}
    out = blocks | old
    f = base | g | {edge(i, j) for i in blocks-v
                    for j in ([39, 40] if i < 2*m else [42])}
    assert marks(out, f) == base | {edge(i, j) for i in range(m, 2*m)
                                    for j in [39, 40]}
    return count


def control(r):
    left, right = set(range(r+1)), set(range(r+1, 2*r+2))
    y = right - {2*r+1}
    e = {edge(i, j) for i in left for j in right if i or j not in y}
    choices = safe(left | right, e)
    cap = max(map(len, choices))
    assert cap == r+1 and left in choices and right in choices
    for row in powers(y | {0}):
        loss = cap - max(len(s) for s in choices if not s & row)
        assert loss == int(0 in row and bool(row & y))


if __name__ == '__main__':
    print('Maximal patterns using sites:', template())
    for r in range(2, 6):
        control(r)
    print('Control rows and marked contacts passed')
