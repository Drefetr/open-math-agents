"""Finite checks of PairElimination.md. Python 3, no packages."""
from itertools import combinations, product
from fractions import Fraction
from math import prod


def subsets(s):
    s = tuple(s)
    for k in range(len(s)+1):
        for row in combinations(s, k):
            yield frozenset(row)


def edges(s):
    return set(combinations(sorted(s), 2))


def cliques(v, g, k):
    return [frozenset(a) for a in combinations(v, k) if edges(a) <= g]


def forbidden(v, g):
    ts = cliques(v, g, 3)
    return ts + [frozenset(e) for e in g - set().union(*map(edges, ts))]


def safe(s, f):
    return not any(a <= s for a in f)


def eliminate(w, u, k):
    reach = {x: {x} for x in w}
    for x, y in k & edges(w):
        reach[x].add(y ^ 1)
        reach[y].add(x ^ 1)
    for x in w:
        for y in w:
            if x in reach[y]:
                reach[y].update(reach[x])
    if any(x ^ 1 in reach[x] and x in reach[x ^ 1] for x in w):
        return None
    starts = {z: set().union(*(reach[x ^ 1] for x in w if (x, z) in k))
              for z in u}  # numbering puts W before U

    def bad(s):
        return any(x ^ 1 in s for x in s)

    dead = {z for z in u if bad(starts[z])}
    pins = {(a, b) for a, b in edges(u-dead) if bad(starts[a] | starts[b])}
    return dead, pins


def check(w, u, g, k):
    choices = [set(a) for a in product(*(range(i, i+2) for i in sorted(w)
                                         if i % 2 == 0)) if not edges(a) & k]
    result = eliminate(w, u, k)
    assert bool(choices) == (result is not None)
    if not choices:
        return 0
    dead, pins = result
    original = forbidden(w | u, g)
    for s in subsets(u):
        ok = any(not (edges(s | a) - edges(s)) & k for a in choices)
        assert ok == (not s & dead and not edges(s) & pins)
    j = (edges(u-dead) & g) | pins
    triangles = [t for t in cliques(u-dead, j, 3) if edges(t) & pins]
    outputs = 0
    for live in subsets(u-dead):
        if not safe(live, triangles):
            continue
        h = j & edges(live)
        assert not cliques(live, h, 4)
        f = forbidden(live, h)
        for s in subsets(live):
            if safe(s, f):
                assert any(safe(s | a, original) for a in choices)
        outputs += 1
    return outputs


def small():
    total = outputs = 0
    for d, n in [(1, 5), (2, 6)]:
        v = set(range(n))
        w = set(range(2*d))
        u = v-w
        pairs = {(x, x+1) for x in w if x % 2 == 0}
        for g in subsets(edges(v)):
            if cliques(v, g, 4):
                continue
            f = forbidden(v, g)
            for last in (False, True):
                k = (edges(u) & g) | pairs
                for t in f:
                    if t & w:
                        k.add(sorted(edges(t)-edges(u))[-1 if last else 0])
                outputs += check(w, u, g, k)
                total += 1
    print(total, "systems,", outputs, "surviving outputs")


def path(d, tight):
    # Each row has two vertices. Direct enumeration only of site and
    # row-use patterns, weighting the mutually interchangeable twins.
    w = set(range(2*d))
    rows = [set(range(2*d+2*i, 2*d+2*i+2)) for i in sorted(w)]
    u = set().union(*rows)
    k = {(x, x+1) for x in range(2*d-1)} | {
        (x, z) for x in w for z in rows[x]}
    dead, pins = eliminate(w, u, k)
    expected = {(a, b) for i in range(d) for j in range(i, d)
                for a in rows[2*i] for b in rows[2*j+1]}
    assert not dead and pins == expected
    # Opposite shores have no site contacts and create no pin triangles.
    assert not cliques(u, pins, 3)
    a = 3*len(w)-len(tight)
    old = max(a+len(s)-len(s & tight) for s in subsets(w) if not edges(s) & k)
    # Slack rows are never better than their opposite sides.
    def rank(f):
        return max(a-len(tight-s) for s in subsets(tight)
                   if not edges(set().union(*(rows[i] for i in s))) & f)
    assert rank(pins) == old-d
    if tight == {0, 2*d-1}:
        assert rank(pins - set(product(rows[0], rows[-1]))) == old-d+1


def matchings(s):
    if not s:
        yield frozenset()
        return
    x = min(s)
    for y in s-{x}:
        for m in matchings(s-{x, y}):
            yield m | {(x, y)}


def credited(d, q):
    labels = set(range(2*d))
    g = (1+q)*d
    r = 2*g+1  # rank test only, no Ramsey price assumption
    for cross in (False, True):
        ms = [m for m in matchings(labels)
              if not cross or all(i < d <= j for i, j in m)]
        for p in set().union(*(set(subsets(m)) for m in ms)):
            prob = Fraction(sum(p <= m for m in ms), len(ms))
            assert prob == Fraction(1, prod(d-i if cross else 2*d-2*i-1
                                            for i in range(len(p))))
    # Two row representatives and two opposite-shore representatives
    # with weights equal to their twin class sizes.
    a, b, x, y = range(2*d, 2*d+4)
    u = {a, b, x, y}
    k = {(i, a if i < d else b) for i in labels} | {(a, x), (b, y)}
    weight = {a: r, b: r, x: r-g, y: r-g}
    for s in subsets(labels | u):
        if not edges(s) & k:
            assert sum(weight[i] for i in s & u)+(1+q)*len(s & labels) <= 2*r
    for m in ms:
        # eliminate uses consecutive pairs. Renumber each sampled matching.
        order = [i for pair in sorted(m) for i in pair]
        ren = {i: order.index(i) if i in labels else i for i in labels | u}
        aux = {tuple(sorted((ren[i], ren[j]))) for i, j in k | m}
        assert eliminate(labels, u, aux) == (set(), {(a, b)})
    out = (k & edges(u)) | {(a, b)}
    assert not cliques(u, out, 3)
    assert max(sum(weight[i] for i in s) for s in subsets(u)
               if not edges(s) & out) == 2*r-g


if __name__ == "__main__":
    small()
    for depth in range(1, 8):
        path(depth, set(range(2*depth)))
        path(depth, {0, 2*depth-1})
    print("Both path families passed through depth 7")
    for d in range(1, 5):
        for q in (0, 1, 3):
            credited(d, q)
    print("Pair probabilities, credits and completed ranks passed")
