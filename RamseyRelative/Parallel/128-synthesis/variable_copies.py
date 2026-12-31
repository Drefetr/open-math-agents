"""Exact local checks for VariableCopies.md, using no LP solver."""
from fractions import Fraction
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers


def independent(v, edges):
    adj = {x: set() for x in v}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    def extend(s, rest):
        yield s
        while rest:
            x = rest.pop()
            yield from extend(s | {x}, rest-adj[x])
    return list(extend(frozenset(), set(v)))


def gap():
    labels = {0, 1}
    base = set(range(2, 9))
    common = {9, 10, 11}
    private = [{2, 3}, {4, 5}]
    e = {edge(i, t) for i in labels for t in private[i]}
    e.update(edge(x, x-3) for x in common)
    f = {}
    for i in labels:
        for pair in combinations(sorted(common), 2):
            p = frozenset(pair)
            y = f[i, p] = 12+len(f)
            contacts = private[i] | {1-i} | {x-3 for x in p} | (common-p)
            e.update(edge(y, x) for x in contacts)
    v = set(range(18))
    assert conflicts(v, e) == e
    sets = independent(v, e)
    assert max(map(len, sets)) == 7
    tops = [s for s in sets if len(s) == 7 and labels & s]
    assert len(tops) == 6
    for (i, p), y in f.items():
        assert private[1-i] | {i, y} | p | {x-3 for x in common-p} in tops
    assert all(2*(len(s)+len(labels & s))-len(s & common) <= 14 for s in sets)
    outside = v-base-labels
    assert all(sum(x in s for s in tops) <= 4 for x in outside)
    assert all(sum(i in s for s in tops) == 3 for i in labels)
    # Dual charges of 1/4 per tight row plus 1/4 per label ceiling.
    assert 2*Fraction(1, 4) == 2-3*Fraction(1, 2)
    for a in powers(labels):
        for z in powers(outside):
            if len(z) < len(a):
                assert any(len(s)+len(s & a)-len(s & z) > 7 for s in sets)
    b = [[int(x in s) for x in sorted(common)] for s in tops if 0 in s]
    assert all(sum(row) == 2 for row in b+list(zip(*b)))
    assert abs(sum(b[0][i]*(b[1][(i+1)%3]*b[2][(i+2)%3] -
                             b[1][(i+2)%3]*b[2][(i+1)%3]) for i in range(3))) == 2
    return len(sets)


def partial(m):
    v = set(range(2*m+1))
    e = {edge(x, (x+1)%m) for x in range(m)}
    e.update(edge(x, m+x) for x in range(m))
    e.update(edge(m+x, 2*m) for x in range(m))
    sets = independent(v, e)
    assert max(map(len, sets)) == m
    assert max(len(s)+(m-1-m//2)*(2*m in s) for s in sets) == m
    assert all(frozenset([i, 2*m]) in sets for i in range(m))


def assignments(t):
    # Private pairs plus an ordinary alternative sharing one point per pair.
    v = set(range(4*t))
    labels = set(range(t))
    base = set(range(t, 3*t))
    outside = v-base-labels
    edges = {edge(i, t+2*i+j) for i in labels for j in (0, 1)}
    edges.update(edge(3*t+i, t+2*i) for i in labels)
    sets = independent(v, edges)
    assert max(map(len, sets)) == len(base)
    # Unit mass on the top of labels and outsiders.
    assert labels | outside in sets
    for b in powers(labels):
        r = {y for x in b for y in base if edge(x, y) in edges}
        p = {y for x in r for y in outside if edge(x, y) in edges}
        assert len(p) >= len(r)-len(b)
        assert ((labels | outside)-b-p) | r in sets


if __name__ == "__main__":
    for m in range(4, 9):
        partial(m)
    for t in range(1, 5):
        assignments(t)
    print("Partial copies and assignments passed. Gap graph independent sets:", gap())
