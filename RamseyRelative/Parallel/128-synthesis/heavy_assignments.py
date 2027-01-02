"""Check the two assignment outcomes and the projection on a shared bank."""
from shared_relay_loss import edge, forbidden, safe, subsets
from common_deficit import family, install
from all_link_types import cap


def model(m, a, b, change):
    assert b > a >= 2*m
    g, I, P, rows = family(m, b)
    for j in range(3*b-a):
        for x in I:
            edge(g, ('w', j), x)
    Y = set.union(*(X for X, _ in rows))
    if change:
        for x in I:
            edge(g, ('y', 0, 0), x)
    return g, I, P, Y


def check(m, a, b):
    c, k = 3*b+3*m, a+m-1
    for change in (False, True):
        g, I, P, Y = model(m, a, b, change)
        S = I | P | {('z', i, j) for i in range(m) for j in (0, 1)}
        assert safe(forbidden(g), S) and len(S) == c
        assert all(len(g[y] & I) > a for y in Y)
        colours = {y: 2*y[1]+int(y[2] == 1) for y in Y}
        tests = []
        for j in range(2*m):
            X = {y for y in Y if colours[y] == j}
            tests.append((X, set.union(*(g[y] & I for y in X))))
        assert all(len(D) > a for _, D in tests)
        out = install(g, I, P, tests, k)
        assert len(out) == len(g)+a+m
        assert all(len(e) < 3 or e <= set(g) for e in forbidden(out))
        if change:
            # Works against any assignment, independently of the other points.
            j = colours[('y', 0, 0)]
            assert tests[j][1] == I
            assert safe(forbidden(out), S | {('site', j)})
        else:
            # For d<t every column is present and all y points absent.
            # One projection uses column 1 first and column 0 second.
            for y in Y:
                if y[2] == 1:
                    assert all(colours[y] != colours[z] for z in Y if z[2] == 0)
            assert all(D != I for _, D in tests)
        if m == 1:
            assert cap(g) == c
            assert cap(out) == c+int(change)


def local_empty():
    g, I, P, Y = model(1, 2, 3, False)
    f = forbidden(g)
    for T in subsets(Y | {('z', 0, i) for i in range(3)}):
        if safe(f, T):
            assert len(T) <= 3
            assert 3-len(T)+int(bool(Y & T)) >= 1


def clique(t):
    n, b = t+1, t+1
    g = {}
    Y = {('y', j) for j in range(n)}
    I = {('i', j, l) for j in range(n) for l in range(b)}
    for j in range(n):
        y = ('y', j)
        edge(g, y, 'p')
        edge(g, y, ('z', j))
        if j < 3:
            edge(g, ('z', j), ('z', (j+1) % 3))
        for x in I:
            if x[1] != j:
                edge(g, y, x)
    for j in range(len(I)-t):
        for x in I:
            edge(g, x, ('w', j))
    S = I | {'p'} | {('z', j) for j in range(1, n)}
    assert len(S) == len(I)+n and safe(forbidden(g), S)
    for y in Y:
        assert I-g[y]
        for x in I-g[y]:
            assert (g[x] & Y) == Y-{y}
        for z in Y-{y}:
            assert I <= (g[y] | g[z])


if __name__ == '__main__':
    clique(2)
    clique(7)
    local_empty()
    check(1, 2, 3)
    check(4, 8, 17)
    print('Empty-trace charges, projected assignment and one changed neighbourhood passed.')
