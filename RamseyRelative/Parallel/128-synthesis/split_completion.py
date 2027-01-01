"""Finite regression tests for SplitCompletion. Standard library only."""
from functools import lru_cache
from itertools import product
from random import Random

from deficit_routes import rank, subs


def ends(edges):
    return frozenset(x for e in edges for x in e)


@lru_cache(None)
def matching(edges):
    if not edges:
        return 0
    a, b = min(edges)
    return max(matching(edges-{(a, b)}),
               1+matching(frozenset((u, v) for u, v in edges if u != a and v != b)))


@lru_cache(None)
def splits(edges, h):
    # Pick the entire left part of a cover and use its compulsory right endpoints.
    left = {a for a, _ in edges}
    result = set()
    for use in subs(left):
        cost = len({b for a, b in edges if a not in use})
        result.update(range(len(use), h-cost+1))
    return frozenset(result)


def lower(h, m, d):
    r = m-d+1
    return max(m, h+1+(d-1)*((h+r)//r))


def test(edges, h):
    best, pay = 0, len(ends(edges))
    for deletion in subs(ends(edges)):
        rem = frozenset((a, b) for a, b in edges if a not in deletion and b not in deletion)
        got = splits(rem, h)
        best = max(best, len(got)-len(deletion))
        if len(got) == h+1:
            pay = min(pay, len(deletion))
        elif got:
            assert any(len(splits(frozenset(e for e in rem if x not in e), h)) > len(got)
                       for x in ends(rem))
    dual = min(matching(edges-q) for q in subs(edges) if len(splits(q, h)) == h+1)
    assert dual == pay
    assert best == max(0, h+1-pay)
    m = matching(edges)
    for d in range(1, min(h+1, pay)+1):
        assert m >= d and len(edges) >= lower(h, m, d)
    return pay


def stars(h, m, d):
    r = m-d+1
    loads = [max(1, (h+1+i)//r) for i in range(r)]
    loads.extend([loads[-1]]*(d-1))
    edges = frozenset((i, (i, j)) for i, a in enumerate(loads) for j in range(a))
    assert len(edges) == lower(h, m, d)
    assert matching(edges) == m
    assert test(edges, h) >= d


def construction(h):
    adj = {}
    def node():
        i = len(adj)
        adj[i] = set()
        return i
    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)
    o, x, z = node(), node(), node()
    for a in (o, x, z):
        join(a, node())
    for i in (x, z):
        for _ in range(h):
            path = [o]+[node() for _ in range(4)]+[i]
            for a, b in zip(path, path[1:]):
                join(a, b)
    left = []
    right = {x: [], z: []}
    for j in range(2*h+2):
        g, u, v = node(), node(), node()
        left.append(g)
        right[x].append(u)
        right[z].append(v)
        for a, b in [(o, g), (g, u), (g, v), (u, x), (v, z)]:
            join(a, b)
        for a in (g, u, v):
            join(a, node())
    old = set(adj)
    cap = 3+4*h+3*(2*h+2)
    assert rank(adj, old) == cap
    for b in subs({x, z}):
        assert rank(adj, old, b | {o}) == cap-h*len(b)
    assert len(left) == 2*(h+1)
    drop = set(left[h:])
    rows = {i: (adj[o] | adj[i])-drop for i in (x, z)}
    for i, other in ((x, z), (z, x)):
        join(o, i)
        for j in range(h+1):
            site = node()
            row = rows[i]-set(left[:j]+right[i][j:h])
            for a in row | {other}:
                join(a, site)
    out = set(adj)-drop
    assert len(out) == len(old)+h
    assert all(not adj[i] & adj[j] & out for i in out for j in adj[i] & out)
    assert rank(adj, out) == cap


if __name__ == "__main__":
    rng = Random(151)
    options = list(product(range(3), range(3, 7)))
    for _ in range(100):
        test(frozenset(rng.sample(options, rng.randrange(9))), rng.randrange(5))
    for case in [(1, 2, 2), (2, 3, 3), (3, 4, 2), (2, 5, 3), (2, 5, 1)]:
        stars(*case)
    for h in (1, 2, 3, 5):
        construction(h)
    print("100 deletion duals, five sharp star bounds and four joint order gains passed.")
