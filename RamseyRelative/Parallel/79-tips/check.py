"""Small regression examples for Tips79. No packages or external inputs."""
from itertools import combinations, product


def sets(X, r=None):
    return (frozenset(A) for i in (range(len(X)+1) if r is None else [r])
            for A in combinations(sorted(X), i))


def graph(n, pairs):
    V = frozenset(range(n))
    E = {frozenset(e) for e in pairs}
    assert all(len(e) == 2 and e <= V for e in E)
    return V, E


def constraints(V, E):
    pairs = {e for e in E if e <= V}
    tri = {t for t in sets(V, 3) if all(e in pairs for e in sets(t, 2))}
    assert not any(all(e in pairs for e in sets(q, 2)) for q in sets(V, 4))
    bare = {e for e in pairs if not any(e <= t for t in tri)}
    return bare, tri


def check(V, E, S):
    """Return cap and projected records. Check against a distinct bit-mask test."""
    bare, tri = constraints(V, E)
    loss = {t for t in tri if len(t & S) == 2}
    assert not any(d <= S for d in bare | tri)

    def selections(bad):
        return {A for A in sets(V) if not any(d <= A for d in bad)}

    C = max(map(len, selections(bare | tri)))
    records = {W for W in selections(bare | (tri-loss)) if S <= W and len(W) == C+1}
    Z = frozenset().union(*(t-S for t in loss))
    e0, t0 = constraints(V, E - set(sets(S, 2)))
    genuine = {W for W in selections(e0 | t0) if S <= W and len(W) == C+1}

    # Recompute safety directly from neighbourhoods in the full vertex type.
    N = [sum(1 << u for u in V if {u, v} in E) for v in sorted(V)]
    M = [sum(1 << u for u in V if {u, v} in E and not {u, v} <= S)
         for v in sorted(V)]
    mask = lambda A: sum(1 << v for v in A)
    roots = mask(S)

    def allowed(m, adj, relax=False):
        for v in V:
            if m >> v & 1:
                for w in V:
                    if w < v and (m & adj[v] & (1 << w)):
                        tips = adj[v] & adj[w]
                        if not tips:
                            return False
                        if relax and (v in S or w in S):
                            if v in S and w in S:
                                continue
                            tips &= ~roots
                        if m & tips:
                            return False
        return True

    masks = range(1 << len(V))
    assert C == max(m.bit_count() for m in masks if allowed(m, N))
    larger = {m for m in masks if m.bit_count() == C+1 and m & roots == roots}
    assert {mask(W) for W in records} == {m for m in larger if allowed(m, N, True)}
    assert {mask(W) for W in genuine} == {m for m in larger if allowed(m, M)}
    return C, {W & Z for W in records}, {W & Z for W in genuine}


def link(V, E, s):
    _, tri = constraints(V, E)
    return {t-{s} for t in tri if s in t and
            any((t-{s}) <= u and s not in u for u in tri)}


def cover(V, edges):
    return min(len(A) for A in sets(V) if all(A & e for e in edges))


def pair_tests():
    S = frozenset([0, 1])
    V, E = graph(8, [tuple(map(int, e)) for e in
                     '01 02 03 04 12 13 15 24 25 36 37 47 56'.split()])
    C, raw, actual = check(V, E, S)
    z, w = frozenset([2]), frozenset([3])
    assert (C, raw, actual) == (4, {z, w}, {z})
    R = V-S-z
    bare, _ = constraints(V, E)
    assert not any(e & S for e in bare)
    assert all(not any(e <= R for e in link(V, E, s)) for s in S)
    a, b = constraints(R, E)
    assert not any(d <= {3, 4, 5} for d in a | b)
    print("thin-spoke test: cap 4, records {2},{3}, genuine {2}, 345 survives")
    V, E = graph(9, [tuple(map(int, e)) for e in
                     '01 02 03 12 13 34 05 25 35 57 16 26 36 68'.split()])
    C, raw, actual = check(V, E, S)
    assert C == 5 and actual == raw == {z, z | w}
    print("singleton test: cap 5, records and genuine {2},{2,3}")


def rectangle(k):
    X, Y, Z = range(2), range(2, 4), range(4, k+4)
    S = frozenset(range(4))
    V, E = graph(k+4, [e for A, B in combinations([X, Y, Z], 2) for e in product(A, B)])
    C, records, _ = check(V, E, S)
    assert C == k+2 and records == set(sets(Z, k-1))
    assert min(len(A) for A in sets(Z) if all(A & W for W in records)) == 2
    R = V-S-{4, 5}
    for s in S:
        D = link(V, E, s)
        assert cover(V, D) == 2 and not any(e <= R for e in D)
    assert len(R) == C-4 and constraints(R, E) == (set(), set())
    print(f"rectangle k={k}: cap {C}, {len(records)} joint records, hit 2, loss {len(V-R)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    pair_tests()
    for k in range(3, 8):
        rectangle(k)
