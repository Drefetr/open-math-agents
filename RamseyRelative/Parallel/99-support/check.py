"""Direct controls for 99. Python 3, standard library only. Run without -O."""
from itertools import combinations, product


def subsets(S):
    for i in range(len(S) + 1):
        yield from map(frozenset, combinations(sorted(S), i))


def edge(a, b):
    return frozenset((a, b))


def pairs(S):
    return map(frozenset, combinations(S, 2))


def mask(S):
    return sum(1 << i for i in S)


class Graph:
    def __init__(self, n, edges):
        self.V = frozenset(range(n))
        self.E = frozenset(edges)
        assert all(e <= self.V and len(e) == 2 for e in self.E)
        self.tri = {t for t in map(frozenset, combinations(self.V, 3))
                    if all(e in self.E for e in pairs(t))}
        self.bare = self.E - {e for t in self.tri for e in pairs(t)}
        self.nei = [mask({a for a in self.V if edge(a, b) in self.E})
                    for b in self.V]

    def free(self):
        return not any(all(e in self.E for e in pairs(q))
                       for q in combinations(self.V, 4))

    def safe(self, R, A):
        return (A <= R and not any(t <= A for t in self.tri) and
                all(any(e < t <= R for t in self.tri) for e in self.E if e <= A))

    def bits(self, domain, selection):
        # Independent implementation using only adjacency and bit intersections.
        if selection & ~domain:
            return False
        rest = selection
        while rest:
            x = (rest & -rest).bit_length() - 1
            rest ^= 1 << x
            later = rest & self.nei[x]
            while later:
                y = (later & -later).bit_length() - 1
                later ^= 1 << y
                common = self.nei[x] & self.nei[y]
                if common & selection or not common & domain:
                    return False
        return True

    def cap(self):
        a = b = 0
        for S in subsets(self.V):
            x, y = self.safe(self.V, S), self.bits(mask(self.V), mask(S))
            assert x == y
            a = max(a, len(S) * x)
            b = max(b, len(S) * y)
        assert a == b
        return a


def systems(g, D, C):
    assert g.safe(g.V, D)
    B = {a for a in g.V - D if any(edge(a, d) in g.bare for d in D)}
    U = g.V - D - B
    Z = {a for a in U if any(e | {a} in g.tri for e in pairs(D))}
    link = {e for e in pairs(U) if any(e | {d} in g.tri for d in D)}
    triples = {t for t in g.tri if t <= U and any(e < t for e in link)}
    raw, broad = {}, {}
    for A in map(frozenset, combinations(U, C + 1 - len(D))):
        if any(t <= A for t in g.tri) or any(e <= D | A for e in g.bare):
            continue
        choices = [{w for w in U - e if e | {w} in g.tri}
                   for e in g.E if e <= A]
        broad[A] = {A.union(ws) for ws in product(*choices)}
        if not any(e <= A for e in link):
            assert A & Z
            raw[A] = broad[A]
    return U, Z, triples, raw, broad


def costs(g, D, C):
    U, Z, triples, raw, broad = systems(g, D, C)
    k = C + 1 - len(D)
    proj = {A & Z for A in raw}
    old = joint = exact = len(U) + 1
    for X in subsets(U):
        R = U - X
        survived = set()
        for A in map(frozenset, combinations(R, k)):
            if g.bits(mask(R), mask(A)):
                survived.add(A)
            assert (A in survived) == g.safe(R, A)
        live = {A for A, exps in broad.items() if any(not X & t for t in exps)}
        assert live == survived
        if not live:
            exact = min(exact, len(X))
        if all(X & t for t in triples):
            if not (live & raw.keys()):
                assert not survived
                joint = min(joint, len(X))
            if all(X & z for z in proj):
                old = min(old, len(X))
        # For every private enlargement check both lift cases directly.
        if survived:
            continue
        for d in X:
            for A, exps in broad.items():
                if not g.bits(mask(R | {d}), mask(A)):
                    continue
                assert any(t & X == {d} for t in exps)
                F = {e for e in g.E if e <= A - {d}
                     and not any(e < t <= R for t in g.tri)}
                assert all(e | {d} in g.tri for e in F)
                assert bool(F) == (d not in A)
                for T in subsets(A - {d}):
                    assert g.bits(mask(R), mask(T)) == all(not e <= T for e in F)
    # Independently optimize the old two stages over all hits, including extras.
    best = min(len(H) + min(len(Y) for Y in subsets(U - H)
                            if all(Y & t for t in triples if t.isdisjoint(H)))
               for H in subsets(Z) if all(H & z for z in proj))
    assert best == old and exact <= joint <= old <= len(U)
    return old, joint, exact


def small():
    hosts = roots = deletions = strict = 0
    V = frozenset(range(5))
    for edges in subsets(list(combinations(V, 2))):
        g = Graph(5, map(frozenset, edges))
        if not g.free():
            continue
        hosts += 1
        C = g.cap()
        for D in subsets(V):
            if D and g.safe(V, D):
                roots += 1
                U, *_ = systems(g, D, C)
                deletions += 2 ** len(U)
                _, joint, exact = costs(g, D, C)
                strict += exact < joint
    print("order 5: hosts, safe nonempty roots, deletions, exact < joint:",
          hosts, roots, deletions, strict)


def examples():
    for n, data, C, tips, genuine, value in [
        (8, "01 02 03 04 12 13 15 24 25 36 37 47 56", 4, ["2", "3"], ["2"], 2),
        (9, "01 02 03 12 13 34 05 25 35 57 16 26 36 68", 5, ["2", "23"],
         ["2", "23"], 1)
    ]:
        g = Graph(n, [frozenset(map(int, e)) for e in data.split()])
        D = edge(0, 1)
        assert g.free() and g.cap() == C
        erased = Graph(n, g.E - {D})
        U, Z, triples, raw, _ = systems(g, D, C)
        assert len(U) == n-2 and not triples
        assert {A & Z for A in raw} == {frozenset(map(int, t)) for t in tips}
        real = {W for W in map(frozenset, combinations(g.V, C+1))
                if erased.bits(mask(g.V), mask(W))}
        assert {W & Z for W in real} == {frozenset(map(int, t)) for t in genuine}
        assert real == {A | D for A in raw if erased.safe(g.V, A | D)}
        assert costs(g, D, C) == (value,) * 3
        print("79 book", n, "cap", C, "costs", (value,) * 3)
    for k in range(3, 8):
        g = Graph(k+4, (edge(i, j) for i, j in combinations(range(k+4), 2)
                        if min(2, i//2) != min(2, j//2)))
        D = frozenset(range(4))
        assert g.free() and g.cap() == k+2
        U, Z, triples, raw, _ = systems(g, D, k+2)
        assert U == Z and len(raw) == k and not triples
        assert costs(g, D, k+2) == (2, 2, 2)
    print("79 tripartite 3..7: all costs 2")
    diamond = Graph(4, set(pairs(range(4))) - {edge(0, 3)})
    assert costs(diamond, frozenset({0}), diamond.cap()) == (1, 1, 0)
    print("diamond: costs 1 1 0")


def tie():
    E = "01 02 03 12 13 14 24 25 34 45"
    g = Graph(6, [frozenset(map(int, e)) for e in E.split()])
    D = edge(0, 1)
    assert g.free() and g.cap() == 4
    U, Z, triples, raw, _ = systems(g, D, 4)
    f = frozenset
    assert Z == {2, 3} and triples == {f([2, 4, 5])}
    assert raw == {f([2, 3, 5]): {U}}
    assert costs(g, D, 4) == (1, 1, 1)
    assert {i for i in U if all(i in t for t in triples | raw[f([2, 3, 5])])} == {2, 4, 5}
    assert all(not g.bits(mask(U-{i}), mask(U-{i})) for i in U)
    print("tie: tip 2 costs 1, tip 3 costs 2. Joint optima 2,4,5. Exact optima 2,3,4,5")


def blocks(j, r, mixed):
    # The core construction, no spanning extension. Independent checks on
    # the full adjacency matrix and on the interface of the bare blocks.
    m = 2 + j + r
    D = frozenset(range(j))
    E = {edge(s, s+1) for s in range(j-1)}
    parts, special, tops = [], [], []
    n = j
    for i in range(m):
        labels = {a: n+a-(i < 2) for a in range(int(i < 2), 13)}
        P = frozenset(labels.values())
        n += len(P)
        parts.append(P)
        special.append(frozenset(labels[a] for a in ([1, 5, 8, 12] if i < 2 else [0])))
        E.update(edge(labels[a], labels[b]) for a, b in combinations(labels, 2)
                 if (a-b) % 13 in (1, 5, 8, 12))
        # A separate set-based check on each block.
        indep = [A for A in subsets(P) if not (set(pairs(A)) & E)]
        assert max(map(len, indep)) == 4
        tops.append([A for A in indep if len(A) == 4])
    Z, T = special[:2]
    L = frozenset(sorted(Z)[:2]) if mixed else frozenset()
    P = [next(iter(S)) for S in special[2:2+j]]
    W = [next(iter(S)) for S in special[2+j:]]
    for s in D:
        E.add(edge(s, P[s]))
        E.add(edge(P[s], W[0]))
        E.update(edge(P[s], z) for z in Z - (L if s == 0 else set()))
        E.update(edge(s, z) for z in Z)
    E.update(edge(z, t) for z in Z for t in T)
    E.update(edge(w, a) for w in W for a in Z | T)
    g = Graph(n, E)
    assert all(not any(all(edge(u, a) in E for a in t) for u in g.V - t)
               for t in g.tri)
    assert g.bare == {e for e in E if any(e <= A for A in parts)}
    assert all({a for a in g.V if edge(a, z) in E and edge(a, t) in E}
               == set(W) for z in Z for t in T)
    if not mixed and r >= 2:
        assert all(sum(e <= t for t in g.tri) >= 2 for e in E - g.bare)
    U = g.V - D
    triples = {t for t in g.tri if t <= U and
               any(e | {d} in g.tri for e in pairs(t) for d in D)}
    assert triples and all(W[0] in t and t & Z for t in triples)
    assert all(min(len(A) for A in subsets(B) if all(A & t for t in ts)) >= 4
               for B, ts in zip(parts, tops))
    # Intersect all block maxima with their attachment labels. All other
    # vertices see only bare block edges. One representative per profile
    # suffices for cross triangles, but test supports in the entire domain.
    reps = [{A & sp: A for A in ts} for sp, ts in zip(special, tops)]
    raw, real, live = set(), set(), set()
    erased = Graph(n, E - {D}) if j == 2 else None
    for choice in product(*(a.values() for a in reps)):
        A = frozenset().union(*choice)
        assert not g.bits(mask(g.V), mask(D | A))
        if g.bits(mask(U), mask(A)):
            live.add(A & Z)
            assert not A.intersection(W)
            assert not g.bits(mask(U - set(W)), mask(A))
        if any(t <= A | D and len(t & D) < 2 for t in g.tri):
            continue
        for K in subsets(W):
            assert g.bits(mask(U-K), mask(A)) == (len(K) < r)
        raw.add(A & Z)
        if erased and erased.bits(mask(g.V), mask(A | D)):
            real.add(A & Z)
    assert live == raw == set(subsets(Z)) - {frozenset()}
    if erased:
        assert real == {a for a in raw if not a & L}
    # Attainment with all roots after removing one tip in the first block.
    z = min(Z)
    top = reps[0][frozenset({z})] - {z}
    top = top.union(D, tops[1][0], *(a[frozenset()] for a in reps[2:]))
    assert len(top) == j + 4*m - 1 and g.safe(g.V, top)
    print("blocks: j, r, thin tips, order, cap, projections:", j, r, len(L),
          n, len(top), len(raw))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    small()
    examples()
    tie()
    blocks(2, 1, False)
    blocks(2, 1, True)
    blocks(2, 2, False)
    blocks(3, 2, False)
