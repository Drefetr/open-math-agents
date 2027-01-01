"""Physical tests for ReturnJoins. No Ramsey-order search."""
from collections import Counter
from itertools import combinations, product
from random import Random

from candidate_reset import safe
from contact_tables import edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph


def induced(g, W):
    return {x: g[x] & W for x in W}


def colour(g, A, k):
    for c in product(range(k), repeat=len(A)):
        f = dict(zip(A, c))
        if all(f[x] != f[y] for x in A for y in g[x] & A):
            return f


def cut(H, A, B, stats):
    # Inclusion-minimal vertex sets of paths with at most two edges.
    paths = {frozenset([x]) for x in A & B}
    for x, y in product(A-B, B-A):
        if x in H[y]:
            paths.add(frozenset([x, y]))
        for z in (H[x] & H[y])-A-B:
            paths.add(frozenset([x, y, z]))
    sets = subs(H)
    hit = min((s for s in sets if all(s & p for p in paths)), key=len)
    packing = {frozenset(): 0}
    for p in paths:
        for s, k in list(packing.items()):
            if not s & p:
                packing[s | p] = max(k+1, packing.get(s | p, 0))
    assert max(packing.values()) == len(hit)
    after = induced(H, set(H)-hit)
    assert not (A & B)-hit
    assert all(x not in after[y] and not after[x] & after[y]
               for x, y in product(A-hit, B-hit))
    stats['dualities'] += 1
    stats['nonzero'] += bool(hit)
    return after


def join(h, A, B, left, right=None):
    # Always compute the lists before inserting edges.
    if right is None:
        contacts = list(product(left, B))
    else:
        contacts = [(x, y) for x, y in product(A, B)
                    if not h[x] & A or not h[y] & B or left[x] == right[y]]
    for x, y in contacts:
        edge(h, x, y)


def verify(g, h, P, d, stats):
    old, new = conflicts(g), conflicts(h)
    choices = subs(P)
    best = 0
    for S in subs(h):
        if safe(S, new):
            assert safe(S, old)
            assert any(len(R) >= d and safe(S | R, old) for R in choices)
            best = max(best, len(S))
            stats['selections'] += 1
    stats['outputs'] += 1
    stats['new marked edges'] += sum(len(e) == 3 and e not in old for e in new)
    return best


def random_trial(rng, stats):
    g = graph(9, [])
    for x, y in combinations(g, 2):
        if rng.random() < .36 and all(not g[v] & g[x] & g[y] for v in g[x] & g[y]):
            edge(g, x, y)
    P = {0, 1}
    H = induced(g, set(g)-P)
    A, B = g[0]-P, g[1]-P
    h = cut(H, A, B, stats)
    U, V = A & h.keys(), B & h.keys()
    join(h, U, V, colour(h, U, 3), colour(h, V, 3))
    verify(g, h, P, 1, stats)
    c = colour(H, A, 2)
    if c is not None:
        X = {x for x in A if c[x] == 0 or not g[x] & A}
        h = cut(H, X, B, stats)
        join(h, A & h.keys(), B & h.keys(), X & h.keys())
        verify(g, h, P, 1, stats)
    if A & B:
        return
    for X in subs(A):
        if any(g[x] & X for x in X):
            continue
        if any(not g[x] & A for x in A-X):
            continue
        if any(y in H[x] and H[x] & H[y] for x, y in combinations(A-X, 2)):
            continue
        h = cut(H, X, B, stats)
        join(h, A & h.keys(), B & h.keys(), X & h.keys())
        verify(g, h, P, 1, stats)
        stats['relaxed'] += any(g[x] & (A-X) for x in A-X)


def control(stats):
    # Odd links, both supported by spare tips. Direct opening preserves cap.
    g = graph(14, [(0, 1)])
    A, B = set(range(4, 9)), set(range(9, 14))
    for i, L in enumerate([A, B]):
        for x in L:
            edge(g, x, min(L)+(x-min(L)+1) % 5)
            edge(g, i, x)
            edge(g, i+2, x)
    h = induced(g, set(g)-{0, 1})
    for host in (g, h):
        f = conflicts(host)
        assert max(len(s) for s in subs(host) if safe(s, f)) == 10
    join(h, A, B, colour(h, A, 3), colour(h, B, 3))
    return verify(g, h, {0, 1}, 1, stats)


def simultaneous(stats):
    # A pentagon template on five independent pivots. Each link has
    # an edge and one isolate. All cross rules use the same old links.
    P = set(range(5))
    g = graph(20, [])
    links = [{5+3*i+j for j in range(3)} for i in range(5)]
    for i in P:
        for x in links[i]:
            edge(g, i, x)
        edge(g, 5+3*i, 6+3*i)
    h = induced(g, set(g)-P)
    for i in P:
        A, B = links[i], links[(i+1) % 5]
        if i % 2:
            join(h, A, B, {5+3*i, 7+3*i})
        else:
            join(h, A, B, colour(h, A, 3), colour(h, B, 3))
    verify(g, h, P, 3, stats)


if __name__ == '__main__':
    rng, stats = Random(151), Counter()
    for _ in range(160):
        random_trial(rng, stats)
    simultaneous(stats)
    assert control(stats) == 6
    print('Odd-cycle drop from 10 to 6 passed')
    print(dict(stats))
    assert stats['relaxed'] and stats['new marked edges'] and stats['nonzero']
