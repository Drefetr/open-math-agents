"""Check integral prices and actual conditional return tables."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe


def subsets(xs):
    return [set(t) for j in range(len(xs)+1) for t in combinations(xs, j)]


def prices():
    rng = Random(151)
    for _ in range(200):
        n = rng.randrange(1, 7)
        w = [rng.randrange(9) for x in range(n)]
        L, R = range(4), range(4, 8)
        A, B = [[set(rng.sample(side, rng.randrange(1, 4)))
                 for x in range(n)] for side in (L, R)]
        s, t = 8, 9
        arcs = {(s, l): 0 for l in L} | {(r, t): 0 for r in R}
        arcs[t, s] = 0
        unit = set(arcs) - {(t, s)}
        paths = []
        for x in range(n):
            u = 10 + 2*x
            arcs[u, u+1] = w[x]
            unit.add((u, u+1))
            arcs.update({(l, u): 0 for l in A[x]})
            arcs.update({(u+1, r): 0 for r in B[x]})
            paths.append([(s, l, u, u+1, r, t, s)
                          for l, r in product(A[x], B[x])])

        def best(x, busy):
            if x == n:
                return 0, set()
            ans = best(x+1, busy)
            for path in paths[x]:
                slots = {path[1], path[4]}
                if slots & busy:
                    continue
                value, used = best(x+1, busy | slots)
                if value+w[x] > ans[0]:
                    ans = value+w[x], used | set(zip(path, path[1:]))
            return ans

        opt, used = best(0, set())
        residual = [(u, v, b) for (u, v), b in arcs.items()
                    if (u, v) not in unit & used]
        residual += [(v, u, -arcs[u, v]) for u, v in used]
        pi = [0]*(10+2*n)
        for _ in pi:
            for u, v, b in residual:
                pi[v] = max(pi[v], pi[u]+b)
        assert all(pi[v] >= pi[u]+b for u, v, b in residual)
        q = {(u, v): max(0, b+pi[u]-pi[v]) for (u, v), b in arcs.items()}
        assert sum(q.values()) == opt
        assert all(e in unit & used or not p for e, p in q.items())
        cover = [q[10+2*x, 11+2*x] for x in range(n)]
        for side, adj, cost in [(L, A, {l: q[s, l] for l in L}),
                                (R, B, {r: q[r, t] for r in R})]:
            for j in range(1, max(cost.values())+1):
                P = {v for v in side if cost[v] >= j}
                for x in range(n):
                    cover[x] += adj[x] <= P
        assert all(a >= b for a, b in zip(cover, w))


def physical(n, individual):
    U = set(range(n))
    D = [(x, (x+1) % n) for x in range(n)]
    groups = [[e] for e in D] if individual else [D[:-1:2], D[1:-1:2], D[-1:]]
    bits = (len(groups)-1).bit_length()
    selectors = [(n+2*j, n+2*j+1) for j in range(bits)]
    edges = D + selectors
    nxt = n + 2*bits
    anchors = []
    for i, matching in enumerate(groups):
        parts = list(map(set, matching))
        parts += [{x} for x in U-set().union(*parts)]
        family = {}
        for part in parts:
            family[nxt] = part
            edges.extend((nxt, x) for x in part)
            edges.extend((nxt, pair[1-((i >> j) & 1)])
                         for j, pair in enumerate(selectors))
            nxt += 1
        anchors.append(family)
    base = set(range(nxt))
    tips = set(range(nxt, nxt+len(edges)))
    edges = edges + [(nxt+j, x) for j, e in enumerate(edges) for x in e]
    graph = links(edges, base | tips)
    assert all(L and not any(e <= L for e in graph) for L in graph.values())
    ground = links(edges, U)
    sets = subsets(U)
    passed = []
    for i, family in enumerate(anchors):
        Y = tips | {pair[(i >> j) & 1] for j, pair in enumerate(selectors)}
        B = set(family)
        assert safe(Y | B, graph)
        assert {x for x in base-Y if safe(Y | {x}, graph)} == U | B
        for z, part in family.items():
            assert {x for x in U if graph.get(frozenset((z, x)), set()) & Y} == part
        survivors = [T for T in sets if safe(Y | T, graph)]
        assert survivors == [T for T in sets if safe(T, ground)]
        # Given T, the only other candidates are independent anchors.
        assert max(len(T)+sum(not (T & P) for P in family.values())
                   for T in survivors) == len(B)
        passed.append({frozenset(T) for T in sets
                       if all(len(T & P) <= 1 for P in family.values())})
    common = set.intersection(*passed)
    assert common == {frozenset(T) for T in sets if safe(T, ground)}
    assert max(map(len, common)) == n//2
    assert all(max(map(len, a & b)) > n//2 for a, b in combinations(passed, 2))


if __name__ == "__main__":
    prices()
    for n in (5, 7, 9):
        for individual in (True, False):
            physical(n, individual)
    print("200 circulation checks and 6 physical table systems passed")
