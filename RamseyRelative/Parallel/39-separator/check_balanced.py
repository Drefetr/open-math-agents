"""Finite controls for Balanced.md. No imports outside the standard library."""
from collections import Counter
from itertools import combinations


def link(g, x, y):
    assert x != y
    g[x].add(y)
    g[y].add(x)


def graph(n, edges):
    g = {i: set() for i in range(n)}
    for x, y in edges:
        link(g, x, y)
    return g


def triangle_free(g):
    return all(x not in g[x] and all(
        x in g[y] and not g[x].intersection(g[y]) for y in g[x]
    ) for x in g)


def stable(g, vertices):
    return all(not g[x].intersection(vertices) for x in vertices)


def sets_of(g):
    """Unique enumeration by first chosen point, independent of the gadget."""
    def walk(rest, chosen):
        yield chosen
        while rest:
            x = rest.pop()
            yield from walk(rest - g[x], chosen | {x})
    return walk(set(g), set())


def alpha(g):
    return max(map(len, sets_of(g)))


def cycle(n):
    return graph(n, [(i, (i+1) % n) for i in range(n)])


def eight():
    g = cycle(8)
    for i in range(4):
        link(g, i, i+4)
    return g


def subdivided():
    # Two subdivisions on each K4 edge. The old vertices have degree three.
    g = graph(16, [])
    for i, (x, y) in enumerate(combinations(range(4), 2)):
        link(g, x, 4+2*i)
        link(g, 4+2*i, 5+2*i)
        link(g, 5+2*i, y)
    return g


# On both inputs the removed edge is 01, except 04 in subdivided().
# Endpoints are local integers. The outputs use tags to separate the blocks.
def build(P, Q, cd, zw, X, Y):
    a, b = 0, 1
    c, d = cd
    z, w = zw
    assert b in P[a] and d in Q[c]
    A, B = P[a] - {b}, P[b] - {a}
    C, D = Q[c] - {d}, Q[d] - {c}
    T = set(Q) - (C | D | {c, d})
    R, S = Q[z] & T, Q[w] & T
    assert z != w and {z, w} <= C | D and not R & S
    assert len(set(X)) == len(X) == len(Y) == len(set(Y))
    assert not set(X) & (A | B | {a, b}) and set(Y) <= T
    assert stable(P, X) and stable(Q, Y)
    xr = {i for i, j in zip(X, Y) if j in R}
    xs = {i for i, j in zip(X, Y) if j in S}

    def tag(t, row):
        return {(t, x) for x in row}

    F = {}
    for t, H, omit in [('p', P, {a, b}), ('q', Q, {c, d})]:
        for x in set(H) - omit:
            F[t, x] = tag(t, H[x] - omit)

    def insert(v, row):
        F[v] = set()
        for x in row:
            link(F, v, x)

    for k, (i, j) in enumerate(zip(X, Y)):
        link(F, ('p', i), ('q', j))
        insert(('f', k), tag('p', P[i]) | tag('q', Q[j]))

    for k, (L, M) in enumerate([(A, R), (B, S), (xs, C), (xr, D), (A, C), (B, D)]):
        insert(('s', k), tag('p', L) | tag('q', M))
    for i, j in [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (4, 5)]:
        link(F, ('s', i), ('s', j))
    return F


def check(P, Q, cd, zw, X, Y):
    assert triangle_free(P) and triangle_free(Q)
    p, q = alpha(P), alpha(Q)
    assert 1 <= p <= q and len(X) == p-1
    F = build(P, Q, cd, zw, X, Y)
    assert triangle_free(F) and len(F) == len(P) + len(Q) + p + 1
    c, d = cd
    z, w = zw
    # Verify actual restorations against P and Q without consulting the rows.
    # Values specify the sets to add on the two sides, by site mask.
    left = {'0': 0, '1': 1, '4': 0, '5': 1, '03': 0, '04': 0,
            '12': 1, '15': 1, '24': 0, '25': 1, '34': 0, '35': 1,
            '034': 0, '125': 1}
    right = {'2': c, '3': d, '03': d, '04': c, '12': c, '15': d,
             '24': c, '25': c, '34': d, '35': d}
    masks = Counter()
    rank = 0
    redirects = 0
    for I in sets_of(F):
        rank = max(rank, len(I))
        sites = ''.join(str(k) for k in range(6) if ('s', k) in I)
        masks[sites] += 1
        J = {i for t, i in I if t == 'p'}
        K = {j for t, j in I if t == 'q'}
        pivot = {'034': z, '125': w}.get(sites)
        for k, (i, j) in enumerate(zip(X, Y)):
            if ('f', k) not in I:
                continue
            if pivot is not None and j in Q[pivot]:
                assert i not in J
                J.add(i)
                redirects += 1
            elif j not in K:
                K.add(j)
            else:
                J.add(i)
        if sites in left:
            J.add(left[sites])
        if sites in right:
            K.add(right[sites])
        if pivot is not None:
            K.update({pivot, d if c in Q[pivot] else c})
        assert len(J) + len(K) == len(I)
        assert stable(P, J) and stable(Q, K)
    assert set(masks) == {''} | set(left) | set(right)
    assert rank <= p+q
    print(f"{p}+{q}  n={len(F):2}  alpha={rank:2}  masks={len(masks)}"
          f"  sets={masks.total():6}  redirects={redirects:4}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    # A square and a common centre, with both orders of the second anchor list.
    for P, X in [(graph(2, [(0, 1)]), []), (cycle(5), [3]), (eight(), [3, 6])]:
        for Q, cd, zw, Y in [(eight(), (0, 1), (4, 5), [3, 6]),
                             (subdivided(), (0, 4), (6, 8), [7, 9])]:
            check(P, Q, cd, zw, X, Y[:len(X)])
            if X:
                check(P, Q, cd, zw, X, Y[::-1][:len(X)])
