"""Compare live Hall tests and split witnesses with intrinsic safety."""
from itertools import combinations
from random import Random
from repeated_opening import links, rank, safe


def subsets(X):
    for n in range(len(X)+1):
        for a in combinations(X, n):
            yield set(a)


def check(V, edges, P, extra):
    G = links(edges, V)
    C = rank(G, V)
    B = V-P
    rows = {i: {v for v in B if frozenset((i, v)) in G} for i in P}
    rows.update(extra)
    assert all(safe(D, G) for D in rows.values())
    exterior = [e for e in G if e <= B]
    isolates = {i: D-set().union(*(e for e in exterior if e <= D))
                for i, D in rows.items()}
    tests = []
    for T in subsets(B):
        if safe(T, G):
            F = {i for i, D in rows.items() if not T & isolates[i]
                 and not any(e <= T & D for e in exterior)}
            tests.append((T, F))
    for U in subsets(P):
        W = P-U
        R = W | set(extra)
        bad = []
        for S in subsets(R):
            out = exterior + [(i, v) for i in U | S for v in rows[i]]
            out += [(i, j) for i in U for j in S if not rows[i] & rows[j]]
            H = links(out, B | U | S)
            best = 0
            for T, F in tests:
                lists = [{i for i in R if e <= rows[i]} for e in exterior
                         if e <= T and not G[e] & (B | U)]
                live = all(S & L for L in lists)
                assert live == safe(T, H)
                if not live:
                    continue
                A = U & F
                for Z in subsets(S & F):
                    left = {i for i in A if all(rows[i] & rows[j] for j in Z)}
                    score = len(T)+len(left)+len(Z)
                    best = max(best, score)
            assert best == rank(H, B | U | S)
            if S == W:
                assert best <= C
            if W <= S and len(S-W) == 1:
                z, = S-W
                witness = any(z in F and len(T)+len(P & F) == C and
                              all(rows[i] & rows[j] for i in U & F for j in S & F)
                              for T, F in tests)
                assert witness == (best > C)
            if best > C and not any(D <= S for D in bad):
                bad.append(S)
                assert best == C+1
                for Q in subsets(B | U | S):
                    if len(Q) != best or not safe(Q, H):
                        continue
                    T = Q & B
                    for j in S-Q:
                        assert any(e <= T and H[e] == {j} for e in exterior)


def control(k):
    V = set(range(4*k))
    P = set(range(2, 4*k, 4))
    edges = []
    for w in P:
        edges.extend([(w-2, w-1), (w-2, w), (w-1, w), (w, w+1)])
    z = 4*k
    for S in subsets(P | {z}):
        X = (V-P) | S
        H = links(edges, X)
        assert rank(H, X) == 3*k-len(P-S)+(z in S)
        if P | {z} == S:
            assert [Q for Q in subsets(X) if len(Q) > 3*k and safe(Q, H)] == [X-P]


if __name__ == "__main__":
    rng = Random(151)
    count = 0
    for _ in range(100):
        V = set(range(7))
        P = {0, 1, 2}
        edges = [e for e in combinations(V, 2) if not set(e) <= P and rng.random() < .48]
        G = links(edges, V)
        if any(len(L) >= 2 and any(e <= L for e in G) for L in G.values()):
            continue
        pool = [D for D in subsets(V-P) if safe(D, G)]
        check(V, edges, P, {7: rng.choice(pool), 8: rng.choice(pool)})
        count += 1
    for k in range(1, 4):
        control(k)
    print(count, "hosts, all splits and submenus passed. Private-tip controls passed.")
