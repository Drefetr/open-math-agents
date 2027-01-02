"""Compare cycle covers with integer packings and check actual witness graphs."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe, rank
from two_tables import subsets

I = range(5)
pairs = [(i, (i+2) % 5) for i in I]


def formula(a, b):
    # For a chosen pair subfamily, buy all uncovered singletons.
    return min(sum(b.values())//2, min(
        sum(b[e] for e in F) + sum(a[i] for i in I if all(i not in e for e in F))
        for F in subsets(set(pairs))))


def check(a, b):
    opt = max(sum(n) for n in product(*(range(x+1) for x in a))
              if all(n[i]+n[j] <= b[i, j] for i, j in pairs))
    assert formula(a, b) == opt
    return opt


def controls(t, K):
    indices = range(t)
    V, E = set(), set()

    def nodes(name, *args, count=1):
        out = {(name, *args, h) for h in range(count)}
        V.update(out)
        return out

    def join(U, W):
        E.update(product(U, W))

    A, P, Y, Z, X, f, g, p, y = ({} for _ in range(9))
    leaves = {}

    def pend(U):
        for v in U:
            leaves[v] = nodes("leaf", *v)
            join({v}, leaves[v])

    for i in indices:
        A[i] = nodes("a", i)
        P[i] = p[i] = nodes("p", i)
        f[i], g[i] = nodes("f", i), nodes("g", i)
        join(A[i], p[i])
        join(p[i], f[i])
        join(f[i], g[i])
        for h in range(2):
            Y[i, h], Z[i, h] = nodes("y", i, h, count=K), nodes("z", i, h, count=K)
            join(A[i], Y[i, h])
            join(Z[i, h], Y[i, h])
            pend(Z[i, h])
        y[i] = {min(Y[i, 0])}
        pend((Y[i, 0] | Y[i, 1])-y[i])
        join(g[i], y[i])

    for i, j in combinations(indices, 2):
        if (i, j) == (0, t-1):
            i, j = j, i
        X[i, j] = nodes("x", i, j, count=K)
        for a, b, h in [(i, j, 0), (j, i, 1)]:
            join(X[i, j], A[a] | Y[a, h] | Z[a, h])
            for sign in range(2):
                R = nodes("r", a, b, sign, count=K)
                P[a] = P[a] | R
                join(R, A[a] | Y[b, sign])
                pend(R)
    # D is a path.
    for i in range(t-1):
        for h in range(2):
            join(Y[i, h], Y[i+1, h])
    G = links(E, V)
    union = lambda d: set().union(*d.values())
    W = V-union(A)
    H = links(E, W)
    assert not any(e <= union(P) for e in G)
    triangles = {e | {v} for e, L in G.items() for v in L}
    expected = set()
    for (i, j), bundle in X.items():
        for a, h in [(i, 0), (j, 1)]:
            for u, v in product(bundle, Y[a, h]):
                assert Z[a, h] <= H[frozenset((u, v))]
                for tip in A[a] | Z[a, h]:
                    expected.add(frozenset((u, v, tip)))
    assert triangles == expected
    assert not any(frozenset(e) in G for L in G.values() for e in combinations(L, 2))
    for i in indices:
        for U, R in [(A[i], P[i]), (p[i], f[i]), (f[i], g[i]), (g[i], y[i])]:
            assert all(not G[frozenset(e)] for e in product(U, R))
    base = union(X) | union(leaves)
    top = base | union(A) | union(g)
    alt = base | union(p) | union(g)
    C = len(base)+2*t
    seen = set()

    def witness(S, graph=G):
        assert len(S) == C and safe(S, graph)
        seen.update(S)

    witness(top)
    witness(alt, H)
    witness(base | union(A) | union(f))
    for v, L in leaves.items():
        S = alt if v[0] == "r" else top
        if v[0] == "y":
            S = (top-A[v[1]]) | p[v[1]]
        witness((S-L) | {v})
    J = set(range(0, t, 2))
    T = alt.copy()
    for i in J:
        T -= p[i] | g[i]
        T |= y[i] | f[i]
    for i in indices:
        witness((top-A[i]-g[i]) | p[i] | y[i])
    witness(T, H)
    assert seen == V and all(not P[i] & T for i in J)
    print("control", t, K, len(V), C, len(triangles))


def actual(rng):
    # Intrinsic avoidance in H, then independent verification in the output.
    A, W = set(I), set(range(5, 10))
    E = [(i, j) for i, j in combinations(range(10), 2)
         if j in W and rng.random() < .33]
    G = links(E, A | W)
    if any(e <= L for e in G for L in G.values()):
        return 0
    H = links(E, W)
    C = rank(G, A | W)
    R = set()
    for v in sorted(W):
        if not any(e <= R | {v} for e in H):
            R.add(v)
    packet = {i: set() for i in A}
    for v in R:
        packet[rng.randrange(5)].add(v)
    rows = [packet[(i-1) % 5] | packet[(i+1) % 5] for i in I]
    good = [S for S in subsets(W) if safe(S, H)]

    def price(D):
        return C-max(len(S) for S in good if not S & D)

    a = [price(D) for D in rows]
    b = {(i, j): price(rows[i] | rows[j]) for i, j in pairs}
    opt = check(a, b)
    n = next(n for n in product(*(range(x+1) for x in a))
             if sum(n) == opt and all(n[i]+n[j] <= b[i, j] for i, j in pairs))
    sites = [i for i in I for _ in range(n[i])]
    out = [(u, v) for u, v in E if u in W]
    for x, i in enumerate(sites, 10):
        out.extend((x, v) for v in rows[i])
        out.extend((x, z) for z, j in enumerate(sites, 10) if (i-j) % 5 == 1)
    V = W | set(range(10, 10+opt))
    graph = links(out, V)
    assert all(not L for e, L in graph.items() if e-W)
    assert not any(safe(set(S), graph) for S in combinations(V, C+1))
    return 1


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(400):
        check([rng.randrange(6) for i in I], {e: rng.randrange(9) for e in pairs})
    assert check([3]*5, dict.fromkeys(pairs, 3)) == 7
    print("401 integer comparisons, actual installations", sum(actual(rng) for _ in range(80)))
    controls(3, 4)
    controls(4, 5)
