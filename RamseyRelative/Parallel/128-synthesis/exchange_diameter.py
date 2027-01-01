"""Direct small tests for ExchangeDiameter. No Ramsey searches."""
from collections import Counter, deque
from itertools import combinations, product
from random import Random

from bare_exchange import alter
from candidate_reset import safe
from contact_tables import add, edge, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from trace_omissions import independent_rank


def distances(g):
    d = {}
    for x in g:
        row = d[x] = dict.fromkeys(g, float("inf"))
        row[x] = 0
        queue = deque([x])
        while queue:
            i = queue.popleft()
            for j in g[i]:
                if row[j] > row[i]+1:
                    row[j] = row[i]+1
                    queue.append(j)
    return d


def diameter(d):
    return max(max(row.values()) for row in d.values())


def bipartite(vertices, edges):
    g = {x: set() for x in vertices}
    for x, y in edges:
        edge(g, x, y)
    col = {}
    for v in g:
        if v in col:
            continue
        col[v] = 0
        stack = [v]
        while stack:
            x = stack.pop()
            for y in g[x]:
                if col.get(y) == col[x]:
                    return False
                if y not in col:
                    stack.append(y)
                    col[y] = 1-col[x]
    return True


def glue(g, x, y):
    assert distances(g)[x][y] >= 4
    h = alter(g, [(x, y)])
    z = max(h)+1
    h[z] = set()
    for a in g[x] | g[y]:
        edge(h, a, z)
    return h


def geometry(h, K, stats):
    d = distances(h)
    R = [e for e in combinations(K, 2) if d[e[0]][e[1]] >= 3]
    far = [(p, q) for p, q in combinations(h, 2) if d[p][q] >= 4]
    works, no_universal = True, True
    for a, b in R:
        out = alter(h, [(a, b)])
        D = distances(out)
        for p, q in far:
            best = min(d[p][a]+d[b][q], d[p][b]+d[a][q])
            assert (D[p][q] <= 3) == (best <= 2)
            stats['distance tests'] += 1
        works &= diameter(D) <= 3
        no_universal &= all(not (out[x]-{u} <= out[u])
                            for x in out for u in out[x])
    if not (works and R and far):
        return
    assert bipartite(K, R)
    stats['bipartite'] += 1
    if no_universal and diameter(d) >= 5:
        centre = set.intersection(*(set(e) for e in R))
        assert centre
        for p, q in far:
            if d[p][q] >= 5:
                assert centre & {p, q}
                assert all({p, q} & set(e) for e in R)
                if p in K and q in K:
                    assert any(set(K)-{p, q} <= h[v] for v in (p, q))
        stats['stars'] += 1


def marks(h):
    return {x: sum(bool(h[x] & h[y]) for y in h[x]) for x in h}


def partner_test(h, stats):
    d = distances(h)
    g = marks(h)
    for q in h:
        far = {x for x in h if d[q][x] >= 4}
        for x in far:
            out = glue(h, x, q)
            assert sum(marks(out).values()) == sum(g.values())+2*(g[x]+g[q])
            after = distances(out)
            for y in far-{x}:
                if d[x][y] > 2:
                    assert after[q][y] > 3
                stats['partner tests'] += 1
            stats['marked glues'] += bool(g[x]+g[q])


def trial(h, stats):
    partner_test(h, stats)
    f = conflicts(h)
    valid = [s for s in subs(h) if safe(s, f)]
    m = max(map(len, valid))
    K = frozenset.intersection(*(s for s in valid if len(s) == m))
    geometry(h, K, stats)
    for a, b in combinations(h, 2):
        if a in h[b] or h[a] & h[b]:
            continue
        after = conflicts(alter(h, [(a, b)]))
        assert (max(len(s) for s in valid if safe(s, after)) == m-1) == ({a, b} <= K)
        stats['replacements'] += 1


def blowup(weights, cycle=False):
    parts, h = [], {}
    for w in weights:
        parts.append([add(h) for _ in range(w)])
    for i in range(0 if cycle else 1, len(parts)):
        for x, y in product(parts[i-1], parts[i]):
            edge(h, x, y)
    return h, parts


def rank(g):
    assert triangle_free(g)
    return independent_rank(g)((1 << len(g))-1)


def control(t):
    g, P = blowup([1, t, t, 1, t, t, 1], True)
    c = 2*t+1
    assert min(map(len, g.values())) == t+1 and diameter(distances(g)) == 3
    p, q = P[0][0], P[6][0]
    h = alter(g, lost=[(p, q)])
    out = alter(h, [(p, P[4][0])])
    assert rank(g) == c and rank(h) == c+1 and rank(out) == c
    assert all(distances(out)[x][q] == 4 for x in P[2])
    assert rank(glue(out, P[2][0], q)) <= c
    # Independently test the two gluings in the diameter-six proof.
    rem = {x: g[x]-{p} for x in g if x != p}
    first = glue(rem, P[1][0], P[5][0])
    second = glue(first, P[1][1], P[5][1])
    assert len(second) == len(g)+1 and triangle_free(second)
    # Renumber the remaining vertices for the bit-mask rank routine.
    assert rank({x-1: {y-1 for y in N} for x, N in second.items()}) <= c


if __name__ == '__main__':
    rng, stats = Random(151), Counter()
    for _ in range(180):
        h = graph(7, [])
        for x, y in combinations(h, 2):
            if rng.random() < .32 and all(not h[v] & h[x] & h[y] for v in h[x] & h[y]):
                edge(h, x, y)
        trial(h, stats)
    # A diameter-five metric with a prescribed two-point kernel.
    h, P = blowup([1, 3, 3, 3, 3, 1])
    geometry(h, {P[0][0], P[5][0]}, stats)
    h, P = blowup([1, 3, 3, 3, 5, 1])
    for x, y in zip(P[4], P[4][1:]+P[4][:1]):
        edge(h, x, y)
    # Geometry alone with a nontrivial star. No extremality assertion.
    geometry(h, {P[0][0], P[4][0], P[5][0]}, stats)
    for t in [2, 3, 7]:
        control(t)
    print(dict(stats))
    assert stats['stars'] and stats['bipartite']
    print('Exchange/gluing and independent two-gluing controls passed')
