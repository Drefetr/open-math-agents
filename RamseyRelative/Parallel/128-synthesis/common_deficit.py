"""Common conditional selection and a growing family of necessary tests."""
from itertools import combinations
from all_link_types import cap
from shared_relay_loss import edge, forbidden, safe, subsets, induced


def family(m, d):
    assert 1 <= m <= d
    I = [{('i', j, k) for k in range(d)} for j in range(3)]
    P = {('p', l) for l in range(m)}
    g, tests = {}, []
    for l in range(m):
        for j in range(3):
            y, z = ('y', l, j), ('z', l, j)
            edge(g, z, ('z', l, (j+1) % 3))
            edge(g, y, z)
            edge(g, y, ('p', l))
            for x in I[j]:
                edge(g, y, x)
            tests.append(({y}, I[j]))
    return g, set.union(*I), P, tests


def install(g, I, P, tests, k):
    out = induced(g, set())
    rows = [X | (I-D) for X, D in tests] + [I | P]*(k+1-len(tests))
    for j, row in enumerate(rows):
        for v in row:
            edge(out, ('site', j), v)
    assert len(out) == len(g)+k+1
    return out


def check(m, d):
    g, I, P, tests = family(m, d)
    a, c, k = 3*d, 3*d+3*m, 3*d+m-1
    assert len(tests) <= a
    for j in range(1, len(tests)+1):
        for L in combinations(tests, j):
            assert len(set.intersection(*(D for _, D in L))) <= a-j
    assert cap(g) == c and cap(induced(g, I)) == c-a
    witness = I | P | {('z', l, j) for l in range(m) for j in (0, 1)}
    assert len(witness) == c and safe(forbidden(g), witness)
    assert all(g[x] & g[i] for x in I for i in P)
    old = induced(g, I | P)
    f = forbidden(old)
    costs = set()
    for T in subsets(old):
        if safe(f, T):
            e = c-a-len(T)
            b = sum(bool(T & X) for X, _ in tests)
            costs.add((e, b))
    assert min(e+b for e, b in costs) == m
    assert all((m-j, j) in costs for j in range(m+1))
    out = install(g, I, P, tests, k)
    assert cap(out) == c
    for j in range(len(tests)):
        alt = install(g, I, P, tests[:j]+tests[j+1:], k)
        T = {('z', l, u) for l in range(m) for u in range(3)}
        for l in range(m):
            T.remove(('z', l, j % 3))
        T.add(('y', j//3, j % 3))
        T.update(set(alt)-set(g))
        assert len(T) == c+1 and safe(forbidden(alt), T)


def marked():
    # Two adjacent points can survive the two trimmed tests together.
    I, A = set(range(4)), {'u', 'v'}
    g = {}
    for j in I:
        edge(g, j, (j+1) % 4)
        for x in A:
            edge(g, j, x)
    b = induced(g, A)
    assert cap(g) == 4 and cap(b) == 2
    out = install(b, I, set(), [(set(), {0}), (set(), {1})], 2)
    f = forbidden(out)
    assert safe(f, {0, 1, ('site', 0), ('site', 1)})
    assert not safe(f, {0, 1, ('site', 2)})
    # Identical physical tip sets are restored by a full site.
    # With one single-point withdrawal the cover test holds.
    edge(g, 'y', 0)
    edge(g, 'y', 'leaf')
    out = install(induced(g, A), I, set(), [({'y'}, {0})], 2)
    c, f = cap(g), forbidden(out)
    excess = [set(T) for j in range(c+1, len(out)+1) for T in combinations(out, j) if safe(f, set(T))]
    assert excess
    for T in excess:
        old = T & set(g)
        assert len(old) == c-2 and 'y' not in old
        assert safe(forbidden(g), old | A)


if __name__ == '__main__':
    marked()
    check(1, 1)
    check(2, 2)
    print('Common maximum, shared withdrawals, every deficit split and all one-test removals passed.')
