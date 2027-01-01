"""Lightweight checks for IntersectionRows. Standard library only."""
from itertools import combinations
from random import Random

from deficit_routes import rank, subs


def check_order(rng):
    n = rng.randrange(1, 7)
    p = set(range(n))
    down = []
    for i in range(n):
        pred = [a for a in down if rng.random() < .36]
        down.append(frozenset({i}).union(*pred))
    ideals = [s for s in subs(p) if all(down[i] <= s for i in s)]
    universal = {i for i in p if all(i in down[j] or j in down[i] for j in p)}

    def valid(rows):
        for group in subs(rows)[1:]:
            a = frozenset.intersection(*group)
            b = frozenset.union(*group)
            t = len(group)
            if min(n-len(a), len(b), 1+len(b-a)) < t:
                return False
        return True

    assert valid([frozenset(range(i)) for i in range(1, n)])
    assert valid(down) == (not universal)
    # Singletons exclude the two extremes. Duplicates fail variation.
    if len(ideals) <= 14:
        assert any(valid(f) for f in combinations(ideals[1:-1], n)) == (not universal)

    # Include all comparable pairs as potential link blockers, even
    # simultaneously impossible ones. Check both shores on every sublist.
    for rows in (down, [frozenset(p-s) for s in down]):
        for group in subs(rows)[1:]:
            common = set.intersection(*(set(s) for s in group))
            for i, j in combinations(p, 2):
                if i in down[j] or j in down[i]:
                    if all({i, j} & s for s in group):
                        assert {i, j} & common


def surgery(h):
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
    drop, pairs = set(), []
    for i in range(2*h+1):
        a, b = node(), node()
        join(o, a)
        join(a, b)
        join(b, x)
        if i >= h:
            c, d, e = node(), node(), node()
            for y, z in [(b, c), (c, d), (d, e), (e, a)]:
                join(y, z)
        if i > h:
            drop.add(a)
        else:
            pairs.append((a, b))
    old = set(adj)
    cap = 2+h+2*(h+1)
    assert rank(adj, old) == cap
    assert rank(adj, old-drop, [o, x]) == cap-h
    base = (adj[o] | adj[x])-drop
    join(o, x)
    for i in range(h+1):
        site = node()
        omit = {a if i == j else b for j, (a, b) in enumerate(pairs)}
        for y in base-omit:
            join(site, y)
    out = set(adj)-drop
    assert len(out) == len(old)+1
    assert all(not adj[i] & adj[j] & out for i in out for j in adj[i] & out)
    assert rank(adj, out) == cap


def marked_surgery():
    # Two incomparable pairs in successive layers. Diagonal matching,
    # one extra crossing contact and an actual triangle at each hub.
    o, x = 0, 1
    u, v = range(2, 6), range(6, 10)
    adj = [set() for _ in range(14)]

    def join(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for a, b in zip(u, v):
        join(o, a)
        join(a, b)
        join(b, x)
    join(u[0], u[2])
    join(v[1], v[3])
    join(u[1], v[2])

    def safe_sets(size):
        ground = set(range(size))
        forbidden = []
        for a, b in combinations(ground, 2):
            if b not in adj[a]:
                continue
            tips = adj[a] & adj[b] & ground
            assert all(not adj[t] & tips for t in tips)
            if not tips:
                forbidden.append({a, b})
            forbidden.extend({a, b, t} for t in tips)
        return [s for s in subs(ground) if not any(f <= s for f in forbidden)]

    old = safe_sets(10)
    cap = max(max(map(len, old)), 3+max(len(s) for s in old if {o, x} <= s))
    join(o, x)
    for i in range(4):
        for j in range(4):
            join(10+i, v[j] if j == i or j//2 < i//2 else u[j])
    out = safe_sets(14)
    assert max(map(len, out)) <= cap
    assert all(s & set(range(10)) in old for s in out)


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(200):
        check_order(rng)
    for h in (1, 2, 3, 5, 8):
        surgery(h)
    marked_surgery()
    print("200 order and link checks, five family gains and a marked surgery passed.")
