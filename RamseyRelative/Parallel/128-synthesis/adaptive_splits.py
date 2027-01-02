"""Check adaptive projections on physical graphs without Ramsey enumeration."""
from shared_relay_loss import edge, forbidden, safe, subsets
from adjacent_splits import split


def available(g, A, P, T, J):
    B = {a for a in A if not any(
        not g[x] & g[a] or g[x] & g[a] & (T | J) for x in T & g[a])}
    F = {frozenset([a, b]) for a in B for b in B & g[a] if g[a] & g[b] & T}
    return B, F


def decoder():
    # One supported external edge, adjacent pivots, a reserve cycle,
    # a bare blocker and both kinds of two-label triangles.
    g = {}
    A = set(range(5))
    P = {10, 11}
    for a in A:
        edge(g, a, (a+1) % 5)
        edge(g, a, 20)
    for x, z in [(10, 11), (10, 21), (11, 21), (10, 0), (10, 22),
                 (0, 22), (1, 23), (2, 24), (2, 25), (24, 25),
                 (24, 26), (25, 26)]:
        edge(g, x, z)
    h = split(g, P, A)
    old, new = forbidden(g), forbidden(h)
    seen = set()
    points = list(h)
    for ids in subsets(range(len(points))):
        S = {points[i] for i in ids}
        if not safe(new, S):
            continue
        T = S & g.keys()
        J = {p for p, bit in S-T}
        B, F = available(g, A, P, T, J)
        seen.add((len(A-B), len(F)))
        for R in subsets(A):
            assert safe(old, T | J | R) == (R <= B and safe(F, R))
    assert (0, 5) in seen and (3, 0) in seen


def groups(r, m):
    # m is arbitrary for these structural tests.
    g = {}
    A = set(range(r))
    Y, P, X = set(), set(), {}
    labels = iter(range(r, r+10*r*(m+2)))
    for i in range(r):
        X[i] = {}
        for _ in range(m):
            p, x, u, v, w = [next(labels) for _ in range(5)]
            P.add(p)
            X[i][x] = p
            for a, b in [(i, p), (i, x), (p, x), (p, u), (p, v),
                         (u, v), (w, u), (w, v)]:
                edge(g, a, b)
        for _ in range(m+2):
            y = next(labels)
            Y.add(y)
            for a in (A-{i}) | set(X[i].values()):
                edge(g, y, a)
    for i in range(0, r, 2):
        for x in X[i]:
            for z in X[i+1]:
                edge(g, x, z)
    h = split(g, P, A | Y)
    # The minimal split omits isolated x. Use the paper's full row.
    for group in X.values():
        for x, p in group.items():
            assert not h[x] & {(p, 0), (p, 1)}
            edge(h, (p, 0), x)
    F = forbidden(h)
    assert all(frozenset([(p, 0), x]) in F for group in X.values() for x, p in group.items())
    assert len(g)-len(h) == 3*r
    W = g.keys()-A-P-Y
    assert all(not W & g[i] & g[x] for i in A for x in W & g[i])
    for i in A:
        for x, p in X[i].items():
            assert all(frozenset([x, z]) in F for z in X[i ^ 1])
            assert g[x] & A == {i}
            bit = next(b for b in (0, 1) if x not in h[p, b])
            assert safe(F, {x, (p, bit)})
            assert not safe(forbidden(g), {x, p, i})
    # Attain all one-per-pair blocker patterns simultaneously.
    for flips in subsets(range(0, r, 2)):
        I = {i+int(i in flips) for i in range(0, r, 2)}
        T = {next(iter(X[i])) for i in I}
        sites = {(p, b) for i in I for x, p in X[i].items()
                 if x in T for b in (0, 1) if x not in h[p, b]}
        assert safe(F, T | sites)
        J = {p for p, b in sites}
        B, pairs = available(g, A, P, T, J)
        assert B == A-I and not pairs and safe(forbidden(g), T | J | B)
    for s in range(r+1):
        # The m*s losses use different labels and different tips.
        assert len({x for i in range(s) for x in X[i]}) == m*s
        assert len({p for i in range(s) for p in X[i].values()}) == m*s
        assert len(A | P)-len(Y)-2*s-m*s+m*s == -r-2*s


if __name__ == '__main__':
    decoder()
    for r, m in [(2, 3), (4, 5), (8, 4)]:
        groups(r, m)
    print("Adaptive splits: projected returns, simultaneous blockers and fixed losses passed.")
