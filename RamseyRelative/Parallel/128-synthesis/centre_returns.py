"""Checks for CentreReturns. No external graph or Ramsey tables."""
from itertools import product

from centre_savings import alpha
from clearing_triples import edge
from selective_targets import data, safe, subsets


def neighbours(E, S):
    return set().union(*(e-{x} for x in S for e in E if x in e))


def check(B):
    # The edge and pentagon are sharp. The even cycle tests Hall only.
    V = set(range(B))
    D = {edge(x, (x+1) % B) for x in V}
    a = alpha(V, D)
    assert all(len(neighbours(D, W)) >= len(W) for W in subsets(V))
    core = set(range(2*B))
    labels = set(range(2*B, 3*B))
    U = core.copy()
    E, paths, leaves = set(), [], set()
    for x, y in D:
        for i, j in product(range(2), repeat=2):
            E.add(edge(x+i*B, y+j*B))
    for x in V:
        closed = neighbours(D, {x}) | {x}
        for i in range(2):
            z = 3*B+2*(i*B+x)
            U.update([z, z+1])
            E.add(edge(z, z+1))
            leaves.add(z+1)
            for y in closed:
                E.add(edge(z, y+i*B))
                E.add(edge(2*B+x, y+i*B))
        u = 7*B+2*x
        U.update([u, u+1])
        paths.append((x, u, u+1, x+B))
        E.update([edge(x, u), edge(u, u+1), edge(u+1, x+B)])
    old_tri, old_bare = data(U | labels, E)
    exterior = E - {e for e in E if e & labels}
    tri, F = data(U, exterior)
    assert len(old_bare) == 5*B and len(F-old_bare) == 2*len(D)
    within = {e for e in exterior-F if e <= core}
    owners = {e: {x for x in V if e | {x+2*B} in old_tri} for e in within}
    assert all(indices == {x % B for x in e} for e, indices in owners.items())
    for e, f in product(within, repeat=2):
        if not e & f and owners[e] & owners[f]:
            assert not safe(e | f, F)

    def install(X, l):
        d = {e for e in within if e <= X}
        f = {e for e in F if e <= X}
        rows = {x: neighbours(F | d, {x}) for x in X}
        output = exterior.copy()
        points = U.copy()
        for j in range(l+1):
            site = {x: 10*B+2*B*j+x for x in X}
            points.update(site.values())
            output |= {edge(site[x], site[y]) for x, y in (f | d if j else f)}
            output |= {edge(site[x], y) for x in X for y in rows[x]}
        actual, bare = data(points, output)
        assert actual == tri and bare == F | (output-exterior)
        return rows

    rows = install(V, 1)
    both = install(core, 1)
    p = 3*B
    c = p+B+a
    ranks = [0]*3
    for W in subsets(core):
        if not safe(W, old_tri | old_bare):
            continue
        take = set(W) | leaves
        for x, u, v, y in paths:
            if x not in W:
                take.add(u)
            elif y not in W:
                take.add(v)
        assert len(take) == p+len({x % B for x in W})
        L = {i for i in labels if safe(take | {i}, old_tri | old_bare)}
        assert safe(take | L, old_tri | old_bare)
        ranks[0] = max(ranks[0], len(take)+len(L))
        if not safe(take, tri | F):
            continue
        ranks[1] = max(ranks[1], len(take))
        # Availability ignoring occupied path interiors dominates every fill.
        A = {x for x in V if not W & rows[x]}
        score = len(take)+len(A)+alpha(A, D)
        assert score <= c
        ranks[2] = max(ranks[2], score)
    assert ranks == [c, c-a, c]
    assert not any(rows[x] & (leaves | {v for _, _, v, _ in paths}) for x in V)
    for i in (0, 1):
        S = leaves | {x+i*B for x in V} | {path[2-i] for path in paths}
        rem = U-{x+(1-i)*B for x in V}
        t, f = data(rem, {e for e in exterior if e <= rem})
        assert safe(S, t | f) and len(S) == c-a
        if i == 0:
            assert not neighbours(F, V) & S and len(S)+B > c
    print("Core size per layer, labelled / exterior / returned ranks:", B, ranks)

    # With both references check the exact residual identity. Interior
    # vertices outside the core can only remove additional available sites.
    if B > 5:
        return
    f = {e for e in F if e <= core}
    J = within | f
    checks = paid = 0
    for W in subsets(core):
        if not safe(W, F | tri):
            continue
        live = set().union(*(owners[e] for e in within if e <= W))
        allowed = {x for x in core if not both[x] & W}
        best = residual = 0
        for Y in subsets(allowed):
            if not safe(Y, f):
                continue
            P = set().union(*(e for e in within if e <= Y))
            assert len(P) == len({x % B for x in P})
            assert not live & {x % B for x in P}
            assert safe(Y-P, J)
            best = max(best, len(Y))
            if P == Y:
                R = allowed-P-neighbours(J, P)
                residual = max(residual, len(P)+alpha(R, J))
            checks += 1
            paid += bool(P)
        assert best == residual <= B-len(live)+alpha(allowed, J)
    assert paid
    print("Joint choices, nonempty paid parts:", checks, paid)


if __name__ == "__main__":
    for size in (2, 5, 6):
        check(size)
