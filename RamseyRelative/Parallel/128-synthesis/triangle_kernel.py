"""Check triangle transport at the pentagon threshold on blown-up links."""
from itertools import product
from collections import defaultdict, Counter


def join(g, a, b):
    g[a].add(b)
    g[b].add(a)


def unit(g, j, l):
    def ring(k, i):
        return [(j, k, i % 5, t) for t in range(l)]
    for i in range(5):
        for k in (0, 1):
            for a, b in product(ring(k, i), ring(k, i+1)+ring(k+2, 0)):
                join(g, a, b)
        for a, b in product(ring(0, i), ring(1, i)+ring(1, i-1)):
            join(g, a, b)
    return ring(2, 0)[0]


def triangles(g):
    return {frozenset((a, b, c)) for a in g for b in g[a] for c in g[a] & g[b]}


def links(T):
    out = defaultdict(lambda: defaultdict(set))
    for t in T:
        for v in t:
            a, b = t-{v}
            join(out[v], a, b)
    return out


def has_five(g, comp):
    # Homomorphic image of a pentagon in a triangle-free graph.
    for x in comp:
        wave = {x}
        for _ in range(5):
            wave = {v for u in wave for v in g[u]}
        if x in wave:
            return True
    return False


def kernel(T):
    while True:
        bad = set()
        for v, g in links(T).items():
            todo = set(g)
            while todo:
                comp = {todo.pop()}
                stack = list(comp)
                while stack:
                    new = g[stack.pop()] & todo
                    todo -= new
                    comp.update(new)
                    stack.extend(new)
                if not has_five(g, comp):
                    bad.update(frozenset((v, a, b)) for a in comp for b in g[a])
        if not bad:
            return T
        T = T-bad


def profile(T):
    counts = Counter(frozenset((a, b) for a in g for b in g[a])
                     for g in links(T).values())
    return len(counts), sorted(counts.values())


def check(l, r):
    g = defaultdict(set)
    h, *centres = [unit(g, j, l) for j in range(r+1)]
    old = triangles(g)
    extra = [(9, i) for i in range(5)]
    for i, x in enumerate(extra):
        join(g, x, extra[i-1])
        join(g, x, h)
    Y = {(10, j) for j in range(r-1)}
    for y in Y:
        g[y] = set()
    T = triangles(g)
    K = kernel(T)
    assert K == old and len(T-K) == 5
    H = {x for x in g[h] if x[:3] == (0, 0, 0)}
    U = {x for v in H for x in g[v] & g[h]}
    V = g[h]-U-H
    assert len(H) == l and not any(g[x] & U for x in U)
    q = defaultdict(set)
    W = set(g)-Y-{h}-set(centres)
    for x in W:
        q[x] = g[x] & W
    copies = {c: [(11, j, a) for a in range(2)] for j, c in enumerate(centres)}
    for c, (a, b) in copies.items():
        for x in g[c] | U:
            join(q, x, a)
        for x in g[c] | V:
            join(q, x, b)
        for d in centres:
            if d != c:
                join(q, a, copies[d][1])
    assert len(q) == len(g)
    result = triangles(q)
    for removed in [set(), H, set(centres), set(g[centres[0]])]:
        before = kernel({t for t in K if not t & (removed | {h})})
        expected = {frozenset(v) for t in before
                    for v in product(*(copies.get(x, [x]) for x in t))}
        cut = {a for x in removed for a in copies.get(x, [x])}
        actual = kernel({t for t in result if not t & cut})
        assert expected == actual
        if not removed:
            assert len(result-actual) == (5+l*l)*r
            assert profile(actual) < profile(K)
    return len(K), len(result)


if __name__ == "__main__":
    for l, r in [(2, 1), (2, 3), (3, 2)]:
        print(l, r, check(l, r))
