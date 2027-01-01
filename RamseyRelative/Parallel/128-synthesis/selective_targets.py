"""Finite diagnostics for SelectiveTargets, independent of Ramsey tables."""
from itertools import combinations, product
from random import Random


def subsets(V):
    for k in range(len(V)+1):
        for A in combinations(V, k):
            yield frozenset(A)


def sides(S):
    return {frozenset(e) for e in combinations(S, 2)}


def data(V, E):
    adj = {x: set() for x in V}
    for x, y in E:
        adj[x].add(y)
        adj[y].add(x)
    tri, bare = set(), set()
    for e in E:
        x, y = e
        tips = adj[x] & adj[y]
        if not tips:
            bare.add(e)
        for z in tips:
            assert not adj[z] & tips
            tri.add(e | {z})
    return tri, bare


def safe(S, F):
    return not any(e <= S for e in F)


def unit(S, P):
    live = [p for p in P if p <= S]
    return not live or any(all(x in e for e in live) for x in live[0])


def projections(rng):
    checks = mixed = charged = lost = 0
    for _ in range(120):
        V = frozenset(range(7))
        E = {e for e in sides(V) if rng.random() < .42}
        if any(sides(A) <= E for A in combinations(V, 4)):
            continue
        tri, F = data(V, E)
        if not tri:
            continue
        # One extra independent label per chosen side, seeing just that side.
        target = set(rng.sample(sorted(E-F, key=sorted), min(5, len(E-F))))
        B = len(target)
        traces = [S for S in subsets(V) if safe(S, tri | F)]
        c = max(len(S)+sum(not e <= S for e in target) for S in traces)
        bundles = [set() for _ in target]
        for e in target:
            for i in rng.sample(range(B), B):
                if all(unit(S, bundles[i] | {e}) for S in traces):
                    bundles[i].add(e)
                    break
            else:
                raise AssertionError("No available bundle")
        O = set(F)
        for T in tri:
            if not sides(T) & target:
                O.update(sides(T))
        for P in bundles:
            for e, f in combinations(P, 2):
                if not e & f and safe(e | f, F):
                    O.update(sides(next(T for T in tri if T <= e | f)))
                    mixed += 1
            for T in tri:
                if sides(T) <= P:
                    O.update(sides(T))
                    mixed += 1
        draws = list(subsets(range(B)))
        active = {A: set().union(*(bundles[i] for i in A)) for A in draws}
        charges = {v: set() for v in V}
        certificates = []
        for T in tri:
            keys = []
            for A in draws:
                if sides(T) <= O | active[A] and sides(T) & active[A]:
                    if not any(Q <= A for Q in keys):
                        keys.append(A)
                        certificates.append((A, T))
                        assert 1 <= len(A) <= 3
                        charges[rng.choice(sorted(T))].add(A)
        for A in draws:
            r = 1 + len(A) % 2
            used = set()
            load = [0]*B
            for Q, T in certificates:
                if Q <= A and not used & T and all(load[i] < r for i in Q):
                    used.update(T)
                    for i in Q:
                        load[i] += 1
            remaining = {i for i in A if load[i] < r}
            paid = active[frozenset(remaining)]
            assert all(T & used or not sides(T) <= O | paid or not sides(T) & paid
                       for T in tri)
            Z = {v for v in V if any(Q <= A for Q in charges[v])}
            charged += bool(Z)
            out = {e for e in O | active[A] if not e & Z}
            ts, bare = data(V-Z, out)
            assert all(e in bare for e in active[A] if not e & Z)
            for S in subsets(V-Z):
                if safe(S, ts | bare):
                    lost += not safe(S, tri | F)
                    assert all(unit(S, P) for P in bundles)
                    assert len(S)+len(A) <= c
                    checks += 1
    assert mixed and charged and lost
    print("Safe outputs, guards, charged draws, newly safe traces:",
          checks, mixed, charged, lost)


def control(q, m):
    # Integer vertices. On the mixed triangle (a,b,c) the main side
    # is ab and the two auxiliary sides are ac and bc.
    s = q*q
    B = s+2*q
    labels = set(range(B))
    V = set(labels)
    E, paths, cells = set(), [], []
    ports = [[] for _ in labels]

    def vertex():
        v = len(V)
        V.add(v)
        return v

    def path(x, y):
        u, v = vertex(), vertex()
        E.update(frozenset(e) for e in ((x, u), (u, v), (v, y)))
        paths.append((x, u, v, y))

    for i in range(B):
        for j in range(m+(i < s)):
            a, b, c, d = [vertex() for _ in range(4)]
            cells.append((a, b, c, d))
            E.update(sides([a, b, c]))
            for w in (a, b, c):
                path(w, d)
            ports[i].append((a, b))
            if j < m:
                path(a, c)
                path(b, c)
            else:
                ports[s+i//q].append((a, c))
                ports[s+q+i%q].append((b, c))
    for i, L in enumerate(ports):
        for a, b in L:
            E.update(sides((i, a, b)))
            for x, y in L:
                if a != x:
                    E.add(frozenset((a, y)))
                    path(a, y)
    t, bare = data(V, E)
    celltri = {frozenset(c[:3]) for c in cells}
    assert t == celltri | {frozenset((i, a, b))
                           for i, L in enumerate(ports) for a, _ in L for _, b in L}
    U = V-labels
    E0 = {e for e in E if e <= U}
    tri, F = data(U, E0)
    assert tri == celltri
    assert len(F-bare) == sum(len(L)*(len(L)-1) for L in ports)
    P = [{frozenset(e) for e in L} for L in ports]
    full = F | set().union(*P)
    main = F | set().union(*P[:s])
    ft, fb = data(U, full)
    mt, mb = data(U, main)
    assert len(ft) == s and not mt
    cap = len(paths)+len(cells)+B

    def witness(chosen, reps):
        S = set(chosen)
        for a, b, c, d in cells:
            S.update((a, b) if (a, b) in reps else (d,))
        for x, u, v, y in paths:
            assert x not in S or y not in S
            S.add(u if x not in S else v)
        return S

    for chosen in (labels, set(), set(range(s)), {0}, {s}):
        S = witness(chosen, {L[0 if i < s else -1] for i, L in enumerate(ports)
                             if i not in chosen})
        assert len(S) == cap and safe(S, t | bare)
        if not chosen:
            assert safe(S, tri | F)
    S = witness(set(), {L[-1] for L in ports[:s]})
    assert len(S) == cap-2*q and safe(S, ft | fb) and safe(S, tri | F)
    assert not safe(S, mt | mb)
    # Check the cell upper bounds, allowing either one or three targets.
    for x, y, z, d in product((0, 1), repeat=4):
        if x+y+z == 3:
            continue
        value = x+y+z+d-d*(x+y+z)
        assert value-y*z-x*z <= 1+x*y
        assert value <= 1+x*y+y*z+x*z
    print("Grid, private count, lost edges, full / main triangles:",
          q, m, len(F-bare), len(ft), len(mt))


if __name__ == "__main__":
    projections(Random(151))
    for q, m in ((2, 3), (4, 2), (7, 4)):
        control(q, m)
