"""Finite diagnostics for CentreSavings. No Ramsey table is used."""
from itertools import combinations, product
from random import Random

from clearing_triples import components, edge
from selective_targets import data, safe, sides, subsets


def alpha(V, E):
    return max(len(S) for S in subsets(V) if safe(S, E))


def traces(rng):
    checks = matches = shared = 0
    V = set(range(7))
    for trial in range(400):
        E = {e for e in sides(V) if rng.random() < .25}
        if any(sides(t) <= E for t in combinations(V, 3)) or not E:
            continue
        # Actual label neighbourhoods are stars in this triangle-free graph.
        # Restrict live stars to a single edge in half the trials.
        P = []
        for i in range(6):
            x = rng.randrange(len(V))
            fan = sorted((e for e in E if x in e), key=sorted)
            P.append(set(rng.sample(fan, min(len(fan), 1 if trial % 2 else 4))))
        B = len(P)
        live = set.union(*P)
        R = {e: {i for i, p in enumerate(P) if e in p} for e in live}
        a = B-len(V)+alpha(V, live)  # smallest deficit allowed by cover cost
        private = {e for e in live if len(R[e]) == 1}
        A = set(range(B))-set().union(*(R[e] for e in private))
        centres = [set.intersection(*map(set, p)) if p else {None} for p in P]
        for choice in product(*centres):
            Q = set(choice)-{None}
            r = B-len(Q)
            X = {v for v in Q if choice.count(v) == 1 and choice.index(v) in A}
            D = live & sides(X)
            assert len(X) >= len(A)-2*r
            assert all(R[e] == {choice.index(x) for x in e} for e in D)
            assert not any(e & X and e-Q for e in live)
            assert r+alpha(X, D) <= a
            q = max([2]+[len(P[i])+1 for i in A])
            assert q*a >= len(A)
            shared += bool(D)
            checks += 1
        if all(len(p) <= 1 for p in P):
            rem = private.copy()
            while True:
                pair = next(((e, f) for e, f in combinations(rem, 2) if e & f), None)
                if pair is None:
                    break
                rem.difference_update(pair)
            assert len(rem) >= B-2*a
            assert len(set().union(*rem)) == 2*len(rem)
            matches += 1
    assert checks and matches and shared
    print("Centre choices, matching traces, nonempty double graphs:", checks, matches, shared)


def packing(rng):
    # A maximal private packing. Check saturation against the true residual
    # deficit, which is stronger here than checking a preassigned h.
    count = positive = 0
    for _ in range(100):
        U = set(range(9))
        E = {e for e in sides(U) if rng.random() < .38}
        if any(sides(t) <= E for t in combinations(U, 4)):
            continue
        T, F = data(U, E)
        if not T:
            continue
        targets = rng.sample(sorted(E-F, key=sorted), min(4, len(E-F)))
        P = targets+[rng.choice(targets)]
        B = len(P)
        # One independent label for each occurrence, seeing the two ends.
        c = max(len(S)+sum(not e <= S for e in P)
                for S in subsets(U) if safe(S, T | F))
        used, sat = set(), set()
        for t in sorted(T, key=sorted):
            for i, e in enumerate(P):
                if not t & used and i not in sat and e <= t and P.count(e) == 1:
                    used.update(t)
                    sat.add(i)
        V = U-used
        t, f = data(V, E & sides(V))
        a = c-alpha(V, t | f)
        assert len(sat) >= B-2*a
        positive += B > 2*a
        count += 1
    # One label over two diagonal pairs. Choose the first triangle for
    # deletion. Leaves on its vertices and the other tip keep the rank tight.
    V = set(range(11))
    E = sides({0, 1, 2}) | sides({3, 4, 5})
    E |= {edge(0, 4), edge(1, 3)} | {edge(10, i) for i in (0, 1, 3, 4)}
    E |= {edge(i, j) for i, j in zip((0, 1, 2, 5), range(6, 10))}
    T, F = data(V, E)
    c = alpha(V, T | F)
    U = V-{10}
    _, bare = data(U, E & sides(U))
    assert edge(0, 4) in bare and edge(1, 3) in bare
    W = U-{0, 1, 2}
    t, f = data(W, E & sides(W))
    assert c == alpha(W, t | f) == 6
    assert safe({3, 4, 6, 7, 8, 9}, t | f)
    print("Random packings, positive random bounds, tight one-ticket control:",
          count, positive, c)


def control(B, m):
    V = set(range(B))
    labels = set(V)
    E, cells, paths, diag = set(), [], [], set()

    def new():
        v = len(V)
        V.add(v)
        return v

    def path(x, y):
        u, v = new(), new()
        E.update([edge(x, u), edge(u, v), edge(v, y)])
        paths.append((x, u, v, y))

    for L in combinations(range(B), 2):
        for _ in range(m):
            u, w, neutral = new(), new(), new()
            a, b = [[new() for _ in range(5)] for _ in range(2)]
            v = a[0]
            cell = {u, w, *a, *b}
            for i in range(5):
                E.update([edge(u, a[i]), edge(w, b[i]), edge(a[i], a[i-1]),
                          edge(b[i], b[i-1]), edge(a[i], b[i]), edge(a[i], b[i-1])])
            diag.add(edge(u, v))
            for x in L:
                E.update([edge(x, u), edge(x, v)])
            for e in sides(cell | {neutral})-{edge(u, v)}:
                path(*e)
            for K, x, y, _, _ in cells:
                if set(K) & set(L):
                    E.update([edge(u, y), edge(x, v)])
                    path(u, y)
                    path(x, v)
            cells.append((L, u, v, neutral, cell))
    T, F = data(V, E)
    U = V-labels
    J = {e for e in E if e <= U}
    tri, bare = data(U, J)
    assert len(tri) == 20*len(cells)
    guards = set.union(*(sides(t) for t in tri if not sides(t) & diag))
    assert guards | bare == J-diag
    for L, u, v, _, cell in cells:
        for z in cell:
            (col, ok), = components(J & sides(cell), z)
            assert not ok and len(col) == 5
        assert {x for x in labels if {u, v, x} in T} == set(L)
    c = len(paths)+len(cells)+B
    for opened in [False, True]:
        S = set() if opened else labels.copy()
        for j, ((x, y), u, v, neutral, _) in enumerate(cells):
            if opened and x % 2 == 0 and y == x+1 and j % m == 0:
                S.update([u, v])
            else:
                S.add(neutral)
        for x, u, v, y in paths:
            assert not {x, y} <= S
            S.add(v if x in S else u)
        assert safe(S, tri | bare if opened else T | F)
        assert len(S) == c-opened*(B//2)
    print("Tickets, cells, labelled and opened witnesses:", B, len(cells), c, c-B//2)


if __name__ == "__main__":
    rng = Random(151)
    traces(rng)
    packing(rng)
    control(4, 3)
    control(6, 2)
