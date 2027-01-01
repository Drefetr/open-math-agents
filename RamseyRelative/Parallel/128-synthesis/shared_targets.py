"""Finite diagnostics for SharedTargets, without computing Ramsey tables."""
from itertools import combinations, product
from random import Random

from clearing_triples import clear, components, edge
from selective_targets import data, safe, sides, subsets


def rows(h):
    def v(r, a):
        return 6*(r % h)+a % 6

    U = set(range(6*h))
    E, F, P, labels = set(), set(), [], []
    for r in range(h):
        for a in range(6):
            F.add(edge(v(r, a), v(r, a+3)))
            for dr, da in [(0, 1), (0, 3), (1, 1), (1, 2), (2, 2), (2, 4)]:
                E.add(edge(v(r, a), v(r+dr, a+da)))
        for i in range(2):
            labels.append({v(r, a) for a in range(6)})
            for b in range(2):
                P.append({edge(v(r, a), v(r, a+1)) for a in range(b, 6, 2)})
    labelled = E | {edge(6*h+i, x) for i, L in enumerate(labels) for x in L}
    data(set(range(8*h)), labelled)
    T, bare = data(U, E)
    assert F == bare
    targets = set.union(*P)
    assert all(not safe(e | f, F) for p in P for e, f in combinations(p, 2))
    for i, L in enumerate(labels):
        assert {e for e in targets if e <= L} == P[2*i] | P[2*i+1]
    O = F.copy()
    for t in T:
        if not sides(t) & targets:
            O |= sides(t)
    assert O == E-targets
    A = {i for i in range(4*h) if i % 4 in (0, 3)}
    assert set.union(*(P[i] for i in A)) == targets
    assert not targets-set.union(*(p for i, p in enumerate(P) if i not in A))
    assert clear(U, E, targets) == E
    for z in U:
        (col, ok), = components(E, z)
        assert ok and {col[x] for x in col if edge(x, z) in targets} == {0, 1}
    print("Rows, union pins, new pins:", h, len(targets), 0)


def draws(rng):
    V = set(range(7))
    stats = [0]*5
    for _ in range(100):
        E = {e for e in sides(V) if rng.random() < .45}
        if any(sides(A) <= E for A in combinations(V, 4)):
            continue
        T, F = data(V, E)
        if not T or any(not ok for v in V for _, ok in components(E, v)):
            continue
        # Labels see a single edge or a two-edge path, one ticket per edge.
        # Ensure the paths are induced and contain no bare edge.
        options = [A for A in subsets(V) if len(A) in (2, 3)
                   and len(E & sides(A)) == len(A)-1 and not sides(A) & F]
        L = [rng.choice(options) for _ in range(4)]
        P, label, groups = [], [], []
        for i, points in enumerate(L):
            group = [None]
            for e in sorted(E & sides(points), key=sorted):
                group.append(len(P))
                P.append(e)
                label.append(i)
            groups.append(group)
        R = {e: {i for i, f in enumerate(P) if e == f} for e in P}
        O = F.copy()
        for t in T:
            if not sides(t) & R.keys():
                O |= sides(t)
        c = max(len(S)+sum(len(g)-1 for g, l in zip(groups, L)
                           if not sides(S & l) & E)
                for S in subsets(V) if safe(S, T | F))
        opp = {}
        for x in V:
            for col, ok in components(E, x):
                assert ok
                for y in col:
                    opp[x, y] = {i for i, f in enumerate(P) for z in col
                                 if col[z] != col[y] and f == edge(x, z)}
        for choices in product(*groups):
            A = set(choices)-{None}
            pins = {e for e in R if R[e] <= A}
            stats[0] += 1
            stats[1] += pins != {P[i] for i in A}
            Z = set()
            for e in pins:
                x, y = sorted(e)
                for j in opp.get((x, y), set()) & A:
                    for k in opp.get((y, x), set()) & A:
                        assert len({label[i] for i in R[e] | {j, k}}) == len(R[e])+2
                        Z.add(x)
                        stats[2] += 1
                        stats[3] += len(R[e]) >= 2
            out = clear(V-Z, {e for e in O | pins if not e & Z},
                        {e for e in pins if not e & Z})
            tri, bare = data(V-Z, out)
            assert all(e in bare or e & Z for e in pins)
            for S in subsets(V-Z):
                if safe(S, tri | bare):
                    assert len(S)+len(A) <= c
                    stats[4] += 1
    assert all(stats)
    print("Draws, changed projections, charges, shared charges, safe sets:", stats)


if __name__ == "__main__":
    for h in (7, 10, 19):
        rows(h)
    draws(Random(151))
