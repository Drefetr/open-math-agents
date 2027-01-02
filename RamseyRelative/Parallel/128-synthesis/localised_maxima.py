"""Ordered individual veto rows, actual avoidance prices and endpoint bans."""
from itertools import combinations, permutations
from all_link_types import cap
from shared_relay_loss import edge, induced, forbidden


def build(r, a):
    P = tuple(range(r))
    I = {'x'+str(t) for t in range(r+a)}
    g = {}
    for i in P:
        y, z = 'y'+str(i), 'z'+str(i)
        edge(g, i, z)
        edge(g, i, y)
        edge(g, y, 'p'+str(i))
        for x in I:
            edge(g, x, 'w'+str(i))
            if x != 'x'+str(i):
                edge(g, z, x)
    return g, P, I


def fit(g, P, I, a, X, J, D=frozenset()):
    R = {i: g[i]-D for i in P}
    owner = {x: i for i in P for x in R[i]}
    assert len(owner) == sum(map(len, R.values()))
    assert not set(owner) & J
    out = induced(g, set(P) | set(D))
    for j, i in enumerate(P):
        u, v = ('u', i), ('v', i)
        for site in [u, v]:
            out.setdefault(site, set())
            for x in R[i]:
                edge(out, site, x)
        for k in P[:j]:
            edge(out, ('u', k), v)
        for x in X[i]:
            if g[x] & R[i]:
                continue
            if x not in R[i]:
                edge(out, u if owner.get(x) in P[:j] else v, x)
    for j in range(a-1):
        for x in I-D:
            edge(out, ('full', j), x)
    if J:
        for x in J:
            edge(out, 'last', x)
        for i in P:
            edge(out, 'last', ('u', i))
    assert len(out)-len(g) == len(P)+a-1+bool(J)-len(D)
    for e in forbidden(out):
        if len(e) == 3:
            original = frozenset(t[1] if isinstance(t, tuple) else t for t in e)
            assert original in forbidden(g)
    return out


def test(r, a):
    g, P, I = build(r, a)
    c = len(I)+2*r
    assert cap(g) == c and cap(induced(g, I)) == c-a
    for i in P:
        x = 'x'+str(i)
        assert cap(induced(g, {x})) < c
        assert {v for v in I if g[v] & g[i]} == I-{x}
    for ban in combinations(I, a-1):
        for b in range(1, r+1):
            for Q in combinations(P, b):
                assert len({x for x in I-set(ban) if any(g[x] & g[i] for i in Q)}) >= b
    X = {i: {'x'+str(i)} | {'y'+str(j) for j in P if j != i} for i in P}
    for order in permutations(P):
        assert cap(fit(g, order, I, a, X, I)) == c
    # Some omitted points formerly belonged to the independent row.
    D = {'x'+str(r)}
    assert cap(fit(g, P, I, a, X, I-D, D)) <= c
    repaired = induced(g, set())
    witness = I | set(P) | {"p"+str(i) for i in P}
    for i in P:
        edge(repaired, "z"+str(i), "x"+str(i))
        assert all(repaired[i] & repaired[x] for x in I)
    assert len(witness) == cap(repaired) == c
    assert not any(e <= witness for e in forbidden(repaired))
    if r > 2 or a > 1:
        return
    # Mark the centres and pair off each z with a new leaf.
    for i in P:
        b, d = 'b'+str(i), 'd'+str(i)
        edge(g, "z"+str(i), "q"+str(i))
        edge(g, b, d)
        edge(g, i, b)
        edge(g, i, d)
    assert cap(g) == c+2*r and cap(induced(g, I)) == c+2*r-a
    assert cap(fit(g, P, I, a, X, I)) <= c+2*r


if __name__ == '__main__':
    for r, a in [(2, 1), (3, 2), (3, 5), (2, 3)]:
        test(r, a)
    print('Endpoint bans, missing maxima, ordered vetoes and marked lifts passed.')
