"""Independent finite checks for ClearedContacts. Standard library only."""
from itertools import combinations, permutations
from math import comb, perm
from fractions import Fraction as Q
from random import Random

from deficit_routes import rank, subs


def safe(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    bad = []
    for i, j in edges:
        tips = adj[i] & adj[j]
        if not tips:
            bad.append({i, j})
        bad.extend({i, j, t} for t in tips)
    return [s for s in subs(range(n)) if not any(t <= s for t in bad)]


def traces(rng):
    u, v = {2, 3}, {4, 5}
    base = {(0, i) for i in u} | {(1, j) for j in v}
    for i, j in combinations(range(2, 8), 2):
        if i in u and j in v:
            continue
        if rng.random() < .38:
            base.add((i, j))
    if any(set(combinations(q, 2)) <= base for q in combinations(range(8), 4)):
        return 0
    c = rng.randrange(3, 7)
    h = rng.randrange(c-1)
    w = safe(8, base)
    listed = [s for s in w if len(s) == c+1-h*({0, 1} <= s)]
    rects = [(s & u, s & v) for s in listed]
    for f in subs({(i, j) for i in u for j in v}):
        e = base | f
        if any(set(combinations(t, 2)) <= e and set(combinations(t, 2)) & f
               for t in combinations(range(8), 3)):
            continue
        hit = all(any(i in a and j in b for i, j in f) for a, b in rects)
        assert hit == all(len(s) <= c-h*({0, 1} <= s) for s in safe(8, e))
        q = frozenset(t for t in f if rng.randrange(2))
        missed = [s for s in listed if not any(set(t) <= s for t in f)]
        missed_q = [s for s in listed if not any(set(t) <= s for t in q)]
        charges = {min(s-{0, 1}) for s in missed} | {i for i, j in f-q}
        assert all(s & charges for s in missed_q)
        surviving = {(i, j) for i, j in base | q if not {i, j} & charges}
        assert all(len(s) <= c-h*({0, 1} <= s) for s in safe(8, surviving)
                   if not s & charges)
    return 1


def sampling(rng):
    p, q = rng.randrange(1, 6), rng.randrange(1, 6)
    a, b = rng.randint(1, p), rng.randint(1, q)
    s = rng.randint(1, min(p, q))
    e = {(i, j) for i in range(p) for j in range(q) if rng.random() < .5}

    def matchings(t):
        for x in combinations(range(p), t):
            for y in permutations(range(q), t):
                yield set(zip(x, y))

    counts = [sum(f <= e for f in matchings(t)) for t in range(min(p, q)+1)]
    r = max(t for t, v in enumerate(counts) if v)
    xsets = list(combinations(range(p), a))
    ysets = list(combinations(range(q), b))
    direct = sum(not any(i in x and j in y for i, j in e)
                 for x in xsets for y in ysets)
    expected = sum(comb(q-len({j for i, j in e if i in x}), b) for x in xsets)
    assert direct == expected
    assert Q(direct, len(xsets)*len(ysets)) <= (1-Q(a*b, p*q))**r
    missed = sum(not f & e for f in matchings(s))
    assert Q(missed, comb(p, s)*perm(q, s)) == sum(
        Q((-1)**t*counts[t]*perm(s, t), perm(p, t)*perm(q, t))
        for t in range(s+1))


def dense(h, r):
    adj = {}

    def node():
        i = len(adj)
        adj[i] = set()
        return i

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    o, x = node(), node()
    join(o, node())
    join(x, node())
    u, v = [], []
    for i in range(r):
        a, b = node(), node()
        u.append(a)
        v.append(b)
        join(o, a)
        join(x, b)
        if i >= h:
            join(a, node())
            join(b, node())
    for a in u:
        for b in v:
            join(a, b)
    c = 2+h+2*(r-h)
    old = set(adj)
    for stage in range(2):
        assert rank(adj, old) == c
        assert rank(adj, old, [o, x]) == c-h
        if stage == 0:
            for i, a in enumerate(u):
                for j, b in enumerate(v):
                    if i != j or i >= h:
                        adj[a].remove(b)
                        adj[b].remove(a)
    base = adj[o] | adj[x]
    join(o, x)
    for j in range(h+1):
        z = node()
        for y in base-set(u[:j])-set(v[j:h]):
            join(z, y)
    assert all(not adj[i] & adj[j] for i in adj for j in adj[i])
    assert len(adj) == len(old)+h+1 and rank(adj, set(adj)) == c


if __name__ == "__main__":
    rng = Random(151)
    n = sum(traces(rng) for _ in range(120))
    for _ in range(150):
        sampling(rng)
    for h in range(1, 6):
        dense(h, 2*h+2)
    print(n, "cleared graphs, 150 sampling checks and five dense surgeries passed.")
