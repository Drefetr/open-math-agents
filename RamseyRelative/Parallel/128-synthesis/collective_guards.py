"""Checks for CollectiveGuards.md. No search for Ramsey graphs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from cut_rewiring import powers


def exclusions():
    # Arbitrary dependencies including a triangle. Check all avoidance sets.
    n = 7
    vs = set(range(n))
    edges = [(i, (i+1) % n) for i in vs] + [(1, 3), (2, 5)]
    nb = {i: {v for e in edges if i in e for v in e if v != i} for i in vs}
    z = {i: F(i+1, n-i) for i in vs}
    law = {s: prod(z[i] for i in s) for s in powers(vs)
           if all(not s & nb[i] for i in s)}
    for a in powers(vs):
        exact = sum(w for s, w in law.items() if not s & a)/sum(law.values())
        bound = prod(1/(1+z[i]/prod(1+z[v] for v in nb[i])) for i in a)
        assert exact <= bound


def link(q):
    n = 5
    edges = {tuple(sorted((i, (i+1) % n))) for i in range(n)}
    col = [0, 1, 0, 1, 2]
    for c in range(3, q):
        old = edges.copy()
        for i, j in old:
            edges.update([(i, n+j), (j, n+i)])
        edges.update((n+i, 2*n) for i in range(n))
        col = col+col+[c]
        n = 2*n+1
    assert all(col[i] != col[j] for i, j in edges)
    return n, edges, col


def physical(q):
    m, h = 5, 2
    l, edges, col = link(q)
    g = {}

    def point():
        v = len(g)
        g[v] = set()
        return v

    def join(x, y):
        assert x != y and y not in g[x]
        g[x].add(y)
        g[y].add(x)

    def triangles():
        return {(i, j, k) for i in g for j in g[i] if i < j
                for k in g[i] & g[j] if j < k}

    def is_safe(s):
        for u in s:
            for v in g[u] & s:
                common = g[u] & g[v]
                assert common and not common & s

    roots = [point() for _ in range(m)]
    a = [point() for _ in roots]
    b = {point() for _ in range(m-h)}
    pins = [[point() for _ in roots] for _ in range(2)]
    for u, v in product(a, b):
        join(u, v)
    leaves = set()
    for _ in range(2*m):
        centre = point()
        for side in pins:
            leaf = point()
            leaves.add(leaf)
            join(centre, leaf)
            for pin in side:
                join(leaf, pin)

    blocks, aux = [], set()
    expected = set()
    for i, u in enumerate(roots):
        join(u, a[i])
        for side in pins:
            join(u, side[i])
        block = [point() for _ in range(l+2)]
        pairs = []
        for x in block[:-1]:
            join(u, x)
        for j, v in enumerate(a):
            join(v, block[-1])
            if i != j:
                join(v, block[-2])
        for s, t in combinations(range(l+2), 2):
            if s == l:
                continue
            x, y = block[s], block[t]
            w, z = point(), point()
            join(w, z)
            aux.update([w, z])
            for side, p in zip(pins, (w, z)):
                for pin in side:
                    join(p, pin)
            if (s, t) in edges:
                join(x, y)
                join(x, w)
                join(y, w)
                expected.update([(u, x, y), (x, y, w)])
            else:
                join(x, w)
                join(y, z)
            pairs.append((w, z))
        blocks.append((block, pairs))
    assert triangles() == expected

    def selection(bank, choices):
        s = set(bank) | leaves
        for (block, pairs), choice in zip(blocks, choices):
            s.update(block[v] for v in choice)
            for w, z in pairs:
                # Prefer the tip leaf, otherwise the free path interior.
                use = z if not g[z] & s else w
                assert not g[use] & s
                s.add(use)
        return s

    cap = m*(1+(l+2)*(l+1)//2)+5*m
    original = selection(a, [min(edges)]*m)
    assert len(original) == cap
    is_safe(original)
    for i, u in enumerate(roots):
        for x in blocks[i][0][:l]:
            g[x].remove(u)
            g[u].remove(x)
    baseline = triangles()
    assert baseline == {t for t in expected if t[0] not in roots}
    for i, u in enumerate(roots):
        forbidden = aux | leaves | b
        for j, (block, _) in enumerate(blocks):
            if j != i:
                forbidden.update(block[-2:])
        assert all(g[u] & g[v] for v in forbidden)
    for j, u in enumerate(roots):
        for i, (block, _) in enumerate(blocks):
            colour = 0 if j < i else 1 if j > i else 2
            for v, c in enumerate(col):
                if c == colour:
                    join(u, block[v])
    assert triangles() == baseline
    for triple in combinations(range(m), 3):
        seen = set().union(*(g[roots[j]] for j in triple))
        choices = []
        for i, (block, _) in enumerate(blocks):
            if i not in triple:
                choices.append((l, l+1))
                continue
            missed = [(s, t) for s, t in edges if not {block[s], block[t]} & seen]
            if not missed:
                assert q <= 4
                break
            choices.append(missed[0])
        else:
            assert q == 5
            excess = selection(b, choices) | {roots[i] for i in triple}
            assert len(excess) == cap+1
            is_safe(excess)


if __name__ == '__main__':
    exclusions()
    for chromatic in (3, 4, 5):
        physical(chromatic)
    print("Exclusion probabilities, pin contacts, support, ordered guards and quiet completions passed.")
