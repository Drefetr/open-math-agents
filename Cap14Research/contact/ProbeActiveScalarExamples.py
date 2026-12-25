"""Small actual graph tests for the direct-contact calculations.

Targets are arbitrary subsets.  They are not labelled as actual witness unions.
Only graph inequalities that apply to an arbitrary target are tested here.
"""
from itertools import combinations
from ProbeActiveScalar import allowance


def graph(n, adjacent):
    return [frozenset(j for j in range(n) if j != i and adjacent(i, j))
            for i in range(n)]


def circulant(k):
    return graph(3 * k - 1, lambda i, j: ((j - i) % (3 * k - 1)) % 3 == 1)


def tripartite_pure(a, b, c, p):
    classes = [0] * a + [1] * b + [2] * c + [3] * p
    def adj(i, j):
        x, y = sorted((classes[i], classes[j]))
        return (x < y < 3) or (x, y) == (2, 3)
    return graph(a + b + c + p, adj)


def safe_max(G, B):
    # Dynamic conflicts are bare edges and pairs completing a triangle
    # with an already selected vertex.  Branch and bound finds the exact cap.
    def visit(nbr, avail, chosen, best):
        while avail and chosen + avail.bit_count() > best:
            bit = avail & -avail
            x = bit.bit_length() - 1
            avail ^= bit
            keep = avail & ~nbr[x]
            updated = nbr.copy()
            for y in G[x]:
                updated[y] |= common[x][y]
            best = visit(updated, keep, chosen + 1, best)
        return max(best, chosen)
    n = len(G)
    def mask(s):
        return sum(1 << x for x in s)
    common = [[mask(G[x] & G[y]) for y in range(n)] for x in range(n)]
    return visit([mask(s) for s in B], (1 << n) - 1, 0, 0)


def check(label, G, expected):
    V = frozenset(range(len(G)))
    for v in V:
        assert v not in G[v] and len(G[v]) <= 14
        assert all((u in G[v]) == (v in G[u]) for u in V)
        assert all(G[u] & G[v] for u in V - G[v] - {v})
        for x, y in combinations(G[v], 2):
            assert x not in G[y] or not (G[x] & G[y] & G[v])
    B = [frozenset(x for x in G[v] if not G[x] & G[v]) for v in V]
    M = [G[v] - B[v] for v in V]
    cap = safe_max(G, B)
    assert cap == expected and cap <= 14
    P = frozenset(v for v in V if not M[v])
    O = [V - G[v] - {v} for v in V]
    def cost(v, x):
        C = G[v] & G[x]
        return 2 * len(B[x] & G[v]) + sum(bool(C & G[z]) for z in C)
    raw = [[cost(v, x) if x in O[v] else 0 for x in V] for v in V]
    def total(A, Y, cap):
        return sum(min(cap, raw[v][x]) for v in A for x in Y)
    trials = {V, frozenset(), V - P}
    trials.update(G)
    trials.update(frozenset(v for v in V if v % k == j)
                  for k in (2, 3, 5) for j in range(k))
    triples = [frozenset((i, j, k)) for i, j, k in combinations(V, 3)
               if j in G[i] and k in G[i] & G[j]]
    coupon = [allowance(len(G[v]), len(B[v]), True) for v in V]
    for A in trials:
        I = V - A
        a = [len(B[v] & A) for v in V]
        q = [len(M[v] & A) for v in V]
        h = [len(B[v] & I) for v in V]
        r = [len(M[v] & I) for v in V]
        assert sum(h[v] for v in A) == sum(a[v] for v in I)
        assert sum(r[v] for v in A) == sum(q[v] for v in I)
        for v in V:
            miss = sum(a[y] == 0 for y in B[v])
            assert total({v}, A, 4) >= 4 * len(O[v] & A) - coupon[v] + 2 * miss
        for v in P & I:
            excess = total(A, {v}, 1000) - total(A, {v}, 4)
            diff = 2 * sum(q[y] for y in G[v])
            assert total(A, {v}, 1000) - total({v}, A, 1000) == diff
            assert excess >= max(0, diff - coupon[v])
        T = [sum(len(tri & I) == j for tri in triples) for j in range(4)]
        ua = sum(2 * (len(B[v]) * (a[v] + q[v]) - a[v])
                 + q[v] * (len(M[v]) - 1) for v in V)
        ui = sum(2 * a[v] * (h[v] + r[v]) + r[v] * q[v] for v in V)
        assert total(A, V, 1000) <= ua - 6 * T[0] - 4 * T[1] - 2 * T[2]
        assert total(I, A, 1000) <= ui - 2 * (T[1] + T[2])
    print(f"{label:22s} n={len(V):2d} cap={cap:2d} pure={len(P):2d} "
          f"triangles={len(triples):3d} targets={len(trials):2d}")
    return len(trials)


def all_targets(G, *, exhaustive=False):
    """Check the most demanding directional target independently at each root.

    The only beneficial outsiders have clipped cost below four. Each of
    those can use at most one bare column. Gains thus separate by column.
    No hypothesis of completion is made.
    """
    V = frozenset(range(len(G)))
    for x in V:
        assert x not in G[x] and all((u in G[x]) == (x in G[u]) for u in V)
        for y, z in combinations(G[x], 2):
            assert y not in G[z] or not (G[x] & G[y] & G[z])
    B = [frozenset(y for y in G[x] if not G[x] & G[y]) for x in V]
    cap = safe_max(G, B)
    assert cap <= 14
    gaps = tight = marked = 0
    for v in V:
        O = V - G[v] - {v}
        def gain(x):
            C = G[v] & G[x]
            return max(0, 4 - 2 * len(G[v] & B[x]) - sum(bool(C & G[z]) for z in C))
        groups = {z: set() for z in B[v]}
        Y = set()
        for x in O:
            if not G[x] & G[v]:
                assert len(G[v]) < 14 and len(G[x]) < 14
                gaps += 1
            if gain(x) == 0:
                continue
            column = B[v] & B[x]
            assert len(column) <= 1
            if column:
                groups[next(iter(column))].add(x)
            else:
                Y.add(x)
        worst = 2 * len(B[v]) + sum(map(gain, Y))
        for group in groups.values():
            value = sum(map(gain, group))
            if value > 2:
                Y.update(group)
                worst += value - 2

        def demand(S):
            unused = sum(not (B[y] & S) for y in B[v])
            return 2 * unused + sum(map(gain, O & S))

        assert worst == demand(Y)
        if exhaustive:
            assert worst == max(demand(frozenset(T)) for i in range(len(V) + 1)
                                for T in combinations(V, i))
        allowance_v = allowance(len(G[v]), len(B[v]), True)
        assert worst <= allowance_v
        tight += int(worst == allowance_v)
        marked += int(len(B[v]) < len(G[v]))
    return len(V), gaps // 2, tight, marked, cap


def incomplete_cases():
    # Remove a matching, leave one vertex isolated, or do both.
    # The safe cap is computed *after* the change of ambient graph.
    for k in (4, 9, 13, 14):
        for count in (1, k):
            missing = {frozenset((i, k+i)) for i in range(count)}
            yield graph(2*k, lambda i, j: (i < k) != (j < k)
                        and frozenset((i, j)) not in missing)
    for k in (3, 6, 11, 13):
        yield circulant(k) + [frozenset()]
    for k in (2, 4, 6):
        F = tripartite_pure(k, k, k, 1)
        yield F + [frozenset()]
        gone = {frozenset((i, i+k)) for i in range(k)}
        yield graph(len(F), lambda i, j: j in F[i] and frozenset((i, j)) not in gone) + [frozenset()]
    for k in (1, 6, 11):
        # A triangle, k bare leaves and an isolated vertex.
        yield tripartite_pure(1, 1, 1, k) + [frozenset()]


def check_incomplete():
    checks = [all_targets(G, exhaustive=len(G) <= 9) for G in incomplete_cases()]
    assert all(gaps for _, gaps, *_ in checks)
    roots, gaps, tight, marked, caps = zip(*checks)
    print(f"{len(checks)} incomplete graphs, {sum(roots)} roots including "
          f"{sum(marked)} marked roots, {sum(gaps)} uncovered pairs, "
          f"{sum(tight)} tight bills, maximum safe-set size {max(caps)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tests = [("K14,14", graph(28, lambda i, j: (i < 14) != (j < 14)), 14)]
    tests.extend((f"circulant {k}", circulant(k), k) for k in (12, 13, 14))
    for a, b, c, p in [(7, 7, 7, 0), (6, 6, 7, 2), (5, 6, 8, 3), (4, 4, 9, 6)]:
        tests.append((f"K{a},{b},{c} plus {p} pure", tripartite_pure(a, b, c, p),
                      max(a + b + p, a + c, b + c)))
    print(sum(check(*sample) for sample in tests), "target sets passed")
    check_incomplete()
