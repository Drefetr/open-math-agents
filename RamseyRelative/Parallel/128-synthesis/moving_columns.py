"""Small checks for common-column transfers. All supports recomputed."""
from itertools import combinations
from shared_relay_loss import edge, forbidden, induced, safe, subsets
from all_link_types import cap
from heavy_assignments import model


def move(g, I, P, classes, k, Z):
    out = induced(g, set())
    Y = set.union(*classes)
    for x in Z:
        for y in g[x] & Y:
            out[x].remove(y)
            out[y].remove(x)
    for j in range(k+1):
        name = ('site', j)
        out[name] = set()
        row = I | P
        if j < len(classes):
            X = classes[j]
            row = X | (I - set.union(*(out[y] for y in X)))
        for v in row:
            edge(out, name, v)
    assert len(out) == len(g)+k+1
    return out


def intervals(g, I, Y, c, t):
    W = set(g)-I-Y
    old = forbidden(g)
    constraints = set()
    for E in subsets(W):
        if safe(old, E):
            u = frozenset(x for x in I if safe(old, E | {x}))
            v = {y for y in Y if safe(old, E | {y})}
            m = c-len(E)
            constraints.add((u, len(u)-m+t, m-len(v)))
    return constraints


def records(g, I, Y, c, t):
    old = forbidden(g)
    cut = {e for e in old if e & I and e & Y}
    pos, neg = set(), set()
    for j, family, f in [(c-t+1, pos, old), (c+1, neg, old-cut)]:
        for seq in combinations(g, j):
            S = set(seq)
            if S & I and safe(f, S):
                family.add(frozenset(S & I))
    return pos, neg


def compare(g, I, P, classes, k, c, extra):
    t, Y = len(classes), set.union(*classes)
    assert cap(g) == c
    pos, neg = records(g, I, Y, c, t)
    bounds = intervals(g, I, Y, c, t)
    for Z in subsets(I):
        good = cap(move(g, I, P, classes, k, Z)) <= c
        assert good == (all(Z & r for r in pos) and not any(d <= Z for d in neg))
        assert good == all(l <= len(Z & u) <= h for u, l, h in bounds)
        assert good == extra(Z)
    return pos, neg


def partial():
    g, I, Y, P = {}, set(range(4)), {4, 5}, {6}
    for i in I:
        edge(g, i, 7)
    for y in Y:
        for i in I | P:
            edge(g, i, y)
    compare(g, I, P, [Y], 2, 5, lambda Z: 1 <= len(Z) <= 3)


def cycle():
    I, g = set(range(5)), {}
    H = {}
    for i in I:
        j = (i+1) % 5
        edge(H, i, j)
        edge(g, i, i+5)
        edge(g, i+5, i+10)
        edge(g, i+10, j)
        edge(g, i, 15)
    def rule(Z):
        return all(
            cap(induced(H, A)) <= 1 for A in (Z, I-Z))
    pos, neg = compare(g, I, set(), [{15}], 1, 7, rule)
    assert all(not rule(Z) for Z in subsets(I))
    for Z in subsets(I):
        if all(r & Z for r in pos) and all(any(r & Z == {x} for r in pos) for x in Z):
            assert any(d <= Z and len(d) >= 2 for d in neg)


def earlier():
    g, I, P, Y = model(1, 2, 3, True)
    first = {y for y in Y if y[2] == 1}
    for changed in (False, True):
        if changed:
            for x in I:
                for y in Y:
                    if x[1] != y[2]:
                        edge(g, x, y)
                    else:
                        g[y].discard(x)
                        g[x].discard(y)
        assert cap(g) == 12
        assert cap(move(g, I, P, [first, Y-first], 2, set())) > 12
        assert cap(move(g, I, P, [first, Y-first], 2, set(sorted(I)[:2]))) == 12


if __name__ == '__main__':
    partial()
    cycle()
    earlier()
    print('Partial transfer, record and interval equivalence, cycle obstruction and both repairs passed.')
