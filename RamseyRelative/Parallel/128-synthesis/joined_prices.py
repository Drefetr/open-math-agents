"""Physical bare joins and repeated coverage, without a Ramsey table."""
from collections import Counter
from itertools import combinations
from math import log2
from random import Random

from repeated_opening import links, safe
from two_tables import subsets


def knapsack(c, t, reward):
    dp = [0]
    for j in range(1, c+1):
        dp.append(max([dp[-1]] + [dp[j-i]+reward(i)
                                  for i in range(1, min(j, t)+1)]))
    return dp[c]


def check_prices(U, I, owner, tables, passing):
    # Independently solve the integral covering problem on capped demands.
    b = Counter(owner[x] for x in I)
    B = set(b)
    assert B in passing
    q = len(I)
    c = max(len(T)+sum(b[x] for x in T) for T in passing)
    items = [(1, {x}) for x in U]
    for table in tables:
        for P in subsets(set.union(*table)):
            X = {x for x in U if table[x] <= P}
            if X:
                items.append((len(P), X))
    assert all(len(B & X) <= t for t, X in items)
    target = tuple(1+b[x] for x in U)
    memo = {}

    def cover(d):
        if not any(d):
            return 0, []
        if d not in memo:
            i = next(x for x in U if d[x])
            options = []
            for t, X in items:
                if i in X:
                    rest = tuple(max(0, k-(x in X)) for x, k in enumerate(d))
                    cost, path = cover(rest)
                    options.append((cost+t, path+[(t, X)]))
            memo[d] = min(options, key=lambda z: z[0])
        return memo[d]

    cost, path = cover(target)
    assert cost == c
    assert sum(len(X) for t, X in path) >= len(U)+q
    profile = [c-q]+[sum(v >= i for v in b.values()) for i in range(1, max(b.values())+1)]
    costs = sorted((t for t, _ in path), reverse=True)
    assert all(sum(costs[:k]) <= sum(profile[:k]) for k in range(1, len(costs)+1))
    for j, (t, _) in enumerate(path):
        assert t <= c-q
        residual = path[:j]+path[j+1:]
        assert all(sum(x in X for _, X in residual) >= b[x] for x in B)


def trial(rng):
    n = rng.randrange(3, 6)
    U = range(n)
    edges = set()
    for e in combinations(U, 2):
        test = links(edges | {e}, U)
        if rng.random() < .45 and not any(f <= L for L in test.values() for f in test):
            edges.add(e)
    G = links(edges, U)
    # Random valid slot systems from capacity-one bare pairs and a
    # global rank bound. Add a random extra option to some labels.
    feasible = [T for T in subsets(U) if safe(T, G)]
    tables = []
    for _ in range(2):
        table = [{x} for x in U]
        for e, tips in G.items():
            x, y = sorted(e)
            if not tips and table[x] == {x} and table[y] == {y} and rng.random() < .65:
                table[x] = table[y] = {n+x}
        if rng.random() < .3:
            table = [set(range(max(map(len, feasible)))) for _ in U]
        else:
            for x in U:
                if rng.random() < .2:
                    table[x] = table[x] | {rng.randrange(n)}
        tables.append(table)
    passing = [T for T in subsets(U)
               if all(len(set().union(*(table[x] for x in S))) >= len(S)
                      for S in subsets(T) for table in tables)]
    assert all(T in passing for T in feasible)
    labels = [rng.choice(U) for _ in range(rng.randrange(2, 8))]
    A = range(n, n+len(labels))
    owner = dict(enumerate(list(U)+labels))
    output = {(x, y) for x, y in combinations(owner, 2)
              if frozenset((owner[x], owner[y])) in G}
    Q = set()
    for e in combinations(A, 2):
        if e not in output and rng.random() < .6:
            if not links(output | {e}, owner)[frozenset(e)]:
                Q.add(e)
                output.add(e)
    layer = links(output, A)
    assert all(not layer[frozenset(e)] for e in Q)
    choices = [S for S in subsets(A) if safe(S, layer)]
    relaxed = [S for S in subsets(A) if {owner[x] for x in S} in passing
               and all(not set(e) <= S for e in Q)]
    assert all({owner[x] for x in S} in feasible and S in relaxed for S in choices)
    for family in (choices, relaxed):
        check_prices(U, max(family, key=len), owner, tables, passing)
    return bool(Q), any(G.values()), max(map(len, relaxed)) > max(map(len, choices))


if __name__ == "__main__":
    rng = Random(151)
    counts = tuple(map(sum, zip(*(trial(rng) for _ in range(120)))))
    assert min(counts) > 0
    p = log2(3)
    for c in range(2, 45):
        for q in range(1, c//2+1):
            k = knapsack(c, c-q, lambda x: x**p)
            assert abs(k-((c-q)**p+q**p)) < 1e-8
            assert k + q**p <= c**p + 1e-8
    print("120 physical trials, with joins, triangles, strict relaxation:", counts)
    print("240 double coverage checks and convex price checks passed")
