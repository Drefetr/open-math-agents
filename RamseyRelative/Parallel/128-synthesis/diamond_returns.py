"""Direct finite checks for the simultaneous diamond exchanges."""
from itertools import combinations


def subsets(vertices):
    for r in range(len(vertices)+1):
        yield from map(set, combinations(sorted(vertices), r))


def conflicts(vertices, edges):
    pairs = {frozenset(e) for e in edges if set(e) <= vertices}
    def clique(t):
        return all(frozenset(e) in pairs for e in combinations(t, 2))
    assert not any(clique(t) for t in combinations(vertices, 4))
    triangles = {frozenset(t) for t in combinations(vertices, 3) if clique(t)}
    return triangles | {e for e in pairs if not any(e <= t for t in triangles)}


def safe(s, forbidden):
    return not any(f <= s for f in forbidden)


def rank(v, fs):
    if not fs:
        return len(v)
    f = next(iter(fs))
    return max(rank(v-{x}, {b for b in fs if x not in b}) for x in f)


def check(m, arcs):
    vertices, edges = set(), []
    def triangle(*t):
        vertices.update(t)
        edges.extend(combinations(t, 2))
    p, z, a, b = [[f'{x}{i}' for i in range(m)] for x in 'pzab']
    for i in range(m):
        triangle(p[i], a[i], b[i])
        triangle(z[i], a[i], b[i])
    for i, j in arcs:
        triangle(p[i], z[j], f'c{i}_{j}')
    e = len(arcs)
    old = conflicts(vertices, edges)
    assert all(len(f) == 3 for f in old)
    exterior = vertices-set(p)
    h = conflicts(exterior, edges)
    t = exterior-set(z)
    assert safe(t, h) and len(t) == 2*m+e == rank(exterior, h)
    assert len([f for f in h if len(f) == 2]) == e
    labels = set(range(m))
    aux = {frozenset(arc) for arc in arcs}
    alpha = rank(labels, aux)
    assert rank(vertices, old) == len(t)+alpha
    for s in subsets(labels):
        exchange = (t-{a[i] for i in s}) | {p[i] for i in s} | {z[i] for i in s}
        assert safe(exchange, old) == safe(s, aux)
    for removed in subsets(labels):
        f = conflicts(labels-removed, aux) if not any(
            all(frozenset(q) in aux for q in combinations(w, 2))
            for w in combinations(labels-removed, 3)) else None
        if f is not None:
            assert rank(labels-removed, f) <= alpha


def weighted():
    # A repeated pivot assignment, a mixed arc, an original tip triangle,
    # and a pair of tips pinned by a point of the selection.
    from math import prod, sqrt
    pos = set(range(4))
    w = [2, 1, 1, 1]
    arcs = [(1, 0), (2, 3)]
    pairs = [{0, 3}]
    triples = [{0, 1, 2}]
    lmax = max(sum(x == i for x, _ in arcs) for i in pos)
    e = [sum(i in p for p in pairs) for i in pos]
    h = [sum(i in p for p in triples) for i in pos]
    r = [1/(4*(1+lmax+e[i]+sqrt(h[i]))) for i in pos]
    expected = 0
    for s in subsets(pos):
        lost = {x for x, y in arcs if x in s and y in s}
        lost |= {max(p, key=lambda i: (r[i], i)) for p in pairs+triples if p <= s}
        live = s-lost
        assert not any(x in live and y in live for x, y in arcs)
        assert not any(p <= live for p in pairs+triples)
        expected += prod(r[i] if i in s else 1-r[i] for i in pos)*sum(w[i] for i in live)
    assert expected >= sum(w[i]*r[i] for i in pos)/2


def repeated():
    # One extra tip pays three pivots. Costs are one and two respectively.
    pivots = set('pqr')
    vertices = pivots | set('zab')
    edges = [('a', 'b')] + [(v, x) for v in pivots | {'z'} for x in 'ab']
    fs = conflicts(vertices, edges)
    assert rank(vertices, fs) == 5
    for payment in [{'a'}, {'a', 'b'}]:
        exchanged = vertices-payment
        assert safe(exchanged, fs)
        assert len(exchanged)-2 == 4-len(payment)


if __name__ == '__main__':
    check(3, [(0, 1), (1, 2), (2, 0)])
    check(4, [(0, 1), (1, 2), (2, 3)])
    check(4, [(0, 2), (2, 1)])
    weighted()
    repeated()
    print('DiamondReturns checks passed')
