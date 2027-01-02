"""Physical and routing checks for OrderedSplits."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from triangle_kernel import join, triangles
from rooted_paths import check
from contact_tables import subs
from candidate_reset import safe


def bans(g):
    T = triangles(g)
    for t in T:
        assert not set.intersection(*(g[x] for x in t))
    return T | {frozenset((x, y)) for x in g for y in g[x] if not g[x] & g[y]}


def physical(r, l, stats):
    g = defaultdict(set)
    D = range(r)
    h = r
    ring = {}
    for i in range(r+1):
        ring[i] = [(i, j) for j in range(5)]
        for j, x in enumerate(ring[i]):
            join(g, x, ring[i][j-1])
            join(g, x, i)
    B = {}
    for i in D:
        for j in range(l):
            x = (i, 5+j)
            B[x] = i
            join(g, h, x)
            join(g, i, x)
    assert all(not g[x] & g[i] for x in g[h] for i in D)
    W = set(g)-set(range(r+1))
    q = defaultdict(set)
    for w in W:
        q[w] = W & g[w]
    U = {ring[h][1], ring[h][4]}
    V = {ring[h][2], ring[h][3]}
    copies = {(i, a): (r+1+i, a) for i in D for a in (0, 1)}
    for (i, a), v in copies.items():
        for w in g[i] | (V if a else U):
            join(q, v, w)
        for b, k in B.items():
            if (i <= k if a else i >= k):
                join(q, v, b)
    for i, j in combinations(D, 2):
        join(q, copies[i, 0], copies[j, 1])
    assert len(q)-len(g) == r-1
    old, new = bans(g), bans(q)
    for b in B:
        assert len(q[b]) == r+1
        assert all(frozenset((b, x)) in new for x in q[b])
    assert all(e in new or any(f <= e for f in new) for e in old if e <= W)
    for J in subs(copies.values()):
        if not safe(J, new):
            continue
        P = {i for (i, a), v in copies.items() if v in J}
        if len(P) < len(J):
            P.add(h)
        assert len(P) == len(J)
        for e in old:
            if e & P and e <= W | P:
                assert not safe(J | (e & W), new)
                stats["cliques"] += 1
    stats["graphs"] += 1


def routes(stats):
    rng = Random(151)
    for _ in range(100):
        r = rng.randint(1, 4)
        n = rng.randint(1, 4)
        labels, steps = [], []
        for x in range(n):
            users = rng.sample(range(r), rng.randint(1, r))
            for i in users[1:]:
                labels.append({i})
                steps.append({x})
        for _ in range(rng.randint(1, 4)):
            labels.append(set(rng.sample(range(r), rng.randint(1, r))))
            steps.append({x for x in range(n) if rng.random() < .5})
        shortage = check(r, n, labels, steps)
        stats["short" if shortage else "full"] += 1


if __name__ == "__main__":
    stats = Counter()
    for r in range(1, 6):
        for l in (1, 4, 11):
            physical(r, l, stats)
    routes(stats)
    print(dict(stats))
