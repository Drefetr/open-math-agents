"""Small exact checks for CollisionRecovery.md, with assertions enabled."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from cut_rewiring import edge, conflicts, safe, rank


def collision(rows):
    return set().union(*(a & b for a, b in combinations(rows, 2)))


def check_laws():
    rows = [{0, 1, 3}, {0, 2, 3}, {0, 2}, {0, 4}]
    m = len(rows)
    vertices = set.union(*rows)
    levels = []
    for p in range(1, m+1):
        with_rep = [collision(r) for r in product(rows, repeat=p)]
        without = [collision(r) for r in combinations(rows, p)]
        probs = {}
        for v in vertices:
            r = sum(v in row for row in rows)
            q = Fraction(r, m)
            f = 1-(1-q)**p-p*q*(1-q)**(p-1)
            assert f == Fraction(sum(v in z for z in with_rep), m**p)
            assert f <= min(1, comb(p, 2)*q*q)
            assert sum(v not in z for z in without) == (
                comb(m-r, p)+r*comb(m-r, p-1))
            probs[v] = f
        levels.append((with_rep, probs))
    (left, a), (right, b) = levels[1:3]
    actual = Fraction(sum(len(x | y) for x in left for y in right),
                      len(left)*len(right))
    assert actual == sum(1-(1-a[v])*(1-b[v]) for v in vertices)


def check_tips():
    # Three triangles share the original centre. Delete it and a common pair.
    vertices = set(range(7))
    pairs = {edge(1, 2), edge(3, 4), edge(5, 6)}
    edges = pairs | {edge(0, i) for i in range(1, 7)}
    rows = [{1, 2, 3, 4}, {3, 4, 5, 6}]
    c = rank(vertices, edges)
    assert c == 6
    for row in rows:
        assert c-max(len(s) for s in safe(vertices, edges)
                     if not any(e <= row & s for e in pairs)) == 2
    paid = collision(rows) | {0}
    old = vertices-paid
    remaining = {e for e in edges if e <= old}
    assert conflicts(old, remaining) == remaining
    out = old | {7, 8}
    installed = remaining | {edge(7, 8)} | {
        edge(i, v) for i, row in enumerate(rows, 7) for v in row-paid}
    assert conflicts(out, installed) == {
        edge(7, 8), frozenset({1, 2, 7}), frozenset({5, 6, 8})}
    assert rank(out, installed) <= c
    assert all((s & old) in safe(vertices, edges) for s in safe(out, installed))
    assert old in safe(out, installed) and old not in safe(old, remaining)


def check_core():
    # A template suffices. No claim that it is extremal.
    n = 35
    def adjacent(i, j):
        return min(abs(i-j), n-abs(i-j)) in {1, 7, 11, 16}
    def independent_sizes(pool):
        yield 0
        for i in pool:
            for size in independent_sizes([j for j in pool
                                           if j > i and not adjacent(i, j)]):
                yield 1+size
    # Translation invariance fixes a first point.
    assert not any(adjacent(0, i) and adjacent(0, j) and adjacent(i, j)
                   for i, j in combinations(range(1, n), 2))
    sizes = {0} | {1+i for i in independent_sizes(
        [j for j in range(1, n) if not adjacent(0, j)])}
    b = max(sizes)
    k, petals = 2*b+1, n*b
    # Subtract the common path contribution throughout. Three options
    # without the centre use no group, a core group or the petal group.
    N = k+petals
    def loss(h, r):
        core_available = min(b+1, k-h)
        return N-max(N-h-r, N-(b+1)+core_available, N-petals+petals-r,
                     1+N-min(b+1, petals))
    for h, r in product(range(k+1), range(petals+1)):
        assert loss(h, r) == min(b, max(0, h-b), r)
        assert not loss(h, r) or 2*h > k
    assert loss(k, b) == b
    assert max(i-loss(k, b*i) for i in sizes) == 0
    assert max(i-loss(k if i else 0, petals if i else 0)
               for i in range(b+1)) == 0
    assert n-k > b
    print("Template order, budget, payment, net gain over input:", n, b, k, n-k-b)


if __name__ == "__main__":
    check_laws()
    check_tips()
    check_core()
    print("Collision laws, frozen tips and compressed selector ranks passed.")
