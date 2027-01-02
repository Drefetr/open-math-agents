"""Local checks at K2, C7 and C5 levels. All nonbipartite link
components of these controls are cycles or independent blow-ups of cycles.
"""
from collections import Counter
from functools import lru_cache
from shared_relay_loss import edge, forbidden, induced


def cap(g):
    @lru_cache(None)
    def cover(F):
        if not F:
            return 0
        e = min(F, key=len)
        return 1+min(cover(frozenset(f for f in F if a not in f)) for a in e)
    return len(g)-cover(frozenset(forbidden(g)))


def filtered(edges, level):
    graph = {}
    for e in edges:
        edge(graph, *e)
    todo = set(graph)
    keep = set()
    while todo:
        a = todo.pop()
        comp, stack = {a}, [a]
        while stack:
            fresh = graph[stack.pop()] & todo
            todo -= fresh
            comp |= fresh
            stack.extend(fresh)
        kind = 1
        for x in comp:
            wave = {x}
            for j in range(1, 8):
                wave = {v for u in wave for v in graph[u]}
                if x in wave and j in (5, 7):
                    kind = max(kind, 3 if j == 5 else 2)
        if kind >= level:
            keep |= comp
    return frozenset(e for e in edges if e <= keep)


def profiles(g, t):
    return {x: filtered({frozenset((a, b)) for a in g[x]
                         for b in g[x] & g[a]}, t) for x in g}


def score(P):
    sizes = Counter(x for x in P.values() if x)
    return len(sizes), sorted(sizes.values())


def ring(g, tag, length, hubs):
    pts = [tag+str(i) for i in range(length)]
    for j, x in enumerate(pts):
        edge(g, x, pts[j-1])
        for h in hubs:
            edge(g, h, x)
    return pts


def split(k, a, b):
    g = {}
    hubs = ['h', 'i', 'j']
    if k:
        ring(g, 'k', k, hubs)
    A = ring(g, 'a', a, ['h'])
    B = ring(g, 'b', b, ['i', 'j'])
    edge(g, A[0], B[0])  # the only cross contact starts in H
    U = {A[1], A[-1]}
    V = set(A)-U-{A[0]}
    out = induced(g, {'h', 'i'})
    for site, extra in [('u', U), ('v', V)]:
        for x in g['i'] | extra:
            edge(out, site, x)
    assert cap(out) <= cap(g)
    for t in range(3, 0, -1):
        old, new = profiles(g, t), profiles(out, t)
        images = {}
        for w in set(g)-{'h', 'i'}:
            lift = set()
            for e in old[w]:
                if 'i' in e:
                    lift.update((e-{'i'}) | {s} for s in ('u', 'v'))
                elif 'h' in e:
                    if w in V and e-{'h'} <= V:
                        lift.add((e-{'h'}) | {'v'})
                else:
                    lift.add(e)
            assert filtered(lift, t) == new[w]
            assert images.setdefault(old[w], new[w]) == new[w]
        assert new['u'] == new['v'] == old['i']
        if old['h'] != old['i']:
            assert score(new) < score(old)
            return t
        assert score(new) <= score(old)
    raise AssertionError('no private difference')


def strip():
    g = {}
    ring(g, 'k', 5, ['h', 'i', 'j'])
    rim = ring(g, 'a', 4, ['h', 'i'])
    out = induced(g, set())
    for x in rim[::2]:
        for h in 'hi':
            out[h].remove(x)
            out[x].remove(h)
    assert cap(out) <= cap(g)
    for t in (3, 2, 1):
        old, new = profiles(g, t), profiles(out, t)
        images = {}
        for w in g:
            assert images.setdefault(old[w], new[w]) == new[w]
        assert score(new) <= score(old)
    assert sum(map(len, profiles(out, 1).values())) < sum(map(len, profiles(g, 1).values()))


if __name__ == '__main__':
    print('first differing levels', [split(*case) for case in
                                      [(5, 7, 7), (5, 2, 2), (0, 5, 5)]])
    strip()
    print('whole-class stripping passed')
