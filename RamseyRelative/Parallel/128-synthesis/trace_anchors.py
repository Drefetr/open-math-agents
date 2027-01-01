"""TraceAnchors checks. Standard library only."""
from itertools import combinations, permutations
from random import Random
from contact_tables import add, edge, rank, realize, subs, triangle_free
from candidate_reset import safe
from exterior_rows import conflicts
from heavy_wiring import graph


def sites(H, D, P):
    seen, rows = set(), []
    for i in P:
        N = H[i]
        near = set().union(*(H[j] for j in N | seen))
        rows.append(N | seen | (D-near-N))
        seen.add(i)
    return rows+[seen | (D-set().union(*(H[i] for i in P)))]


def install(H, Y, rows):
    # Use fresh keys to leave deleted old indices unused.
    G = {i: H[i]-Y for i in H if i not in Y}
    for i, row in enumerate(rows, max(H)+1):
        G[i] = set()
        for j in row-Y:
            edge(G, i, j)
    return G


def physical(seed, marks, packet):
    rng = Random(seed)
    D, P = set(range(5)), [5, 6]
    H = graph(11, [(5, 7), (5, 8), (6, 9), (6, 10), (7, 9)])
    for i, j in enumerate((7, 9)):
        if marks & (1 << i):
            edge(H, j, j+1)
    for v in range(7, 11):
        edge(H, v, rng.randrange(2))
    if seed % 2:
        edge(H, 5, 2)
    if seed % 3:
        edge(H, 6, 3)
    if seed == 0 and marks == 0:
        for v in D:
            edge(H, 7, v)
    bans = conflicts(H)
    R = [s for s in subs(H) if safe(s, bans)]
    c = max(map(len, R))
    packs = [D-{0}] if packet else []
    h = c-max(len(s) for s in R if not D & s)-len(packs)
    if h < 1 or any(len(s)+1 >= c for s in R if packet and not s & packs[0]):
        return []
    results = []
    for order in permutations(P):
        for Y in [set(), {0}, {1}, {7}]:
            N = set()
            bad = set()
            tops = [s for s in R if len(s) == c and not s & Y]
            for i in order:
                near = H[i] | set().union(*(H[v] for v in H[i]))
                bad.update(s for s in tops if i in s and s & D <= near | N)
                N |= H[i]
            bad.update(s for s in tops if s & D <= N)
            rows = packs+[D]*(h-1)+sites(H, D, order)
            G = install(H, Y, rows)
            assert len(G) == len(H)+h+len(packs)+len(P)-len(Y)
            f = conflicts(G)
            # Freeze all output tips. No conflict needs two new sites.
            assert all(len(e-set(H)) <= 1 for e in f)
            size = max(len(s)+sum(safe(s | {i}, f) for i in set(G)-set(H))
                       for s in subs(set(H)-Y) if safe(s, f))
            exact = False
            for T in tops:
                if not safe(T, f):
                    continue
                allowed = set()
                for i in order:
                    if i in T:
                        allowed |= H[i] | set().union(*(H[v] for v in H[i]))
                        break
                    allowed |= H[i]
                exact |= T & D <= allowed
            assert size == c+1 if exact else size <= c
            assert not exact or bad
            results.append((bool(bad), size > c, len(packs)))
    return results


def ordering():
    rng = Random(151)
    success = 0
    for _ in range(80):
        P = set(range(5))
        U = {i: {i} for i in P}
        Z = {i: {i, 5} for i in P}
        tops = [(set(rng.sample(range(7), 2)), set(rng.sample(range(5), rng.randint(1, 3))))
                for _ in range(rng.randrange(15))]
        if _ % 2:
            U = {i: set() for i in P}

        def step(A, i):
            region = Z[i] | set().union(*(U[j] for j in A))
            return not any(i in T and not T & A and S <= region for S, T in tops)

        reachable = {frozenset()}
        for A in subs(P):
            if A in reachable:
                reachable.update(A | {i} for i in P-A if step(A, i))
        def passes(order):
            for S, T in tops:
                region = set()
                for i in order:
                    if i in T:
                        if S <= region | Z[i]:
                            return False
                        break
                    region |= U[i]
            return True
        exists = any(passes(order) for order in permutations(P))
        assert exists == (frozenset(P) in reachable)
        if not any(U.values()):
            A = set()
            while A != P:
                i = next((v for v in P-A if step(A, v)), None)
                if i is None:
                    break
                A.add(i)
            assert (A == P) == exists
        success += exists
    assert 0 < success < 80
    print("80 ordering comparisons, successful:", success)


def separation():
    p, l = 2, 2
    D, U = set(range(4)), {0, 1}
    H, cap = realize({s: max(0, p-len(s)) for s in subs(D)}, D)
    P = [add(H) for _ in range(l)]
    for i in P:
        y = add(H)
        for v in U | {i}:
            edge(H, v, y)
    for i, j in combinations(P, 2):
        a, b = add(H), add(H)
        edge(H, a, b)
        for w, x in [(a, i), (b, j)]:
            edge(H, w, x)
            edge(H, w, add(H))
    c = cap+l*l
    Y = {0}
    assert triangle_free(H)
    for s in subs(D):
        assert rank(H, set(H)-(D-s), s) == c-max(0, p-len(s))
    for red in subs(D-Y):
        split = install(H, Y, [D, red, D-Y-red])
        edge(split, len(H)+1, len(H)+2)
        assert triangle_free(split) and rank(split, set(split)) > c
    G = install(H, Y, [D]+sites(H, D, P))
    assert triangle_free(G) and rank(G, set(G)) == c
    assert len(G) == len(H)+p+1
    G = install(H, {P[-1]}, [D]+sites(H, D, P))
    assert triangle_free(G) and rank(G, set(G)) == c
    assert len(G) == len(H)+p+1
    print("Physical complete traces, all 8 splits failed, anchored gain 1")


if __name__ == "__main__":
    cases = [x for seed in range(6) for marks in range(4) for packet in range(2)
             for x in physical(seed, marks, packet)]
    print("Physical outputs, certified, excess, packet cases:", len(cases),
          sum(not b for b, e, r in cases), sum(e for b, e, r in cases),
          sum(r for b, e, r in cases))
    assert any(not b and r for b, e, r in cases) and any(e for b, e, r in cases)
    ordering()
    separation()
