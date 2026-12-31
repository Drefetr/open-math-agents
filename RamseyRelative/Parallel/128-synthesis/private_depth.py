"""Checks for PrivateDepth.md. Run with assertions enabled."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, safe, powers
from marked_depth import nb, marks


def crown(a, b):
    # Finite unequal-class example of (2), no asymptotic degree claim.
    x, y = set(range(a)), set(range(a, a+b))
    e = {edge(i, j) for i in x for j in y if i != j-a}
    for s in safe(x | y, e):
        if 2*len(s) < min(a, b):
            continue
        for u in (x, y):
            if 2*len(u & s) >= len(s):
                assert len(s-u) <= len(u)-len(s)
    return x, y, e


def installations():
    rng = Random(151)
    x, y, edges = crown(3, 4)
    sites = x | y
    old = set(range(7, 12))
    g = {edge(i, j) for i, j in combinations([7, 8, 9], 2)}
    # Shared 7 and private pairs (8,10), (9,11). Mixed blockers 78 and 79.
    original = set(safe(old, g))
    tests = 0
    for _ in range(12):
        order = rng.sample(sorted(sites), len(sites))
        active = {i for i in sites if all(order.index(i) < order.index(j)
                                          for j in nb(edges, i))}
        f = g | edges | {edge(i, 7) for i in active}
        for i in sites:
            f.update(edge(i, j) for j in ([8, 10] if i in x else [9, 11]))
        graph = old | sites
        assert not marks(graph, f) & edges
        assert len(marks(graph, f)-g) <= 2*len(sites)
        for s in safe(graph, f):
            u = s & old
            assert u in original
            for color, z, private in [(x, 8, 10), (y, 9, 11)]:
                if not s & color:
                    continue
                assert private not in u
                if s & color & active:
                    assert not {7, z} <= u
                # A mixed blocker projects to a shared singleton.
                unseen = {7} if (s & color) - active else set()
                projected = {7} if {7, z} <= u else set()
                assert projected <= unseen
                tests += 1
    return tests


def positions(n, t):
    # Eliminate path interiors exactly. Optimize over all option subsets.
    options = {(i, x) for i in range(n-t) for x in range(n)}
    pairs = [e for e in combinations(options, 2)
             if e[0][0] == e[1][0] or e[0][1] == e[1][1]]
    subsets = powers(options)
    sizes = {}
    for y in powers(range(n)):
        sizes[y] = len(y)+max(len(a)-sum(x in y for _, x in a)
                                -sum(i in a and j in a for i, j in pairs)
                                for a in subsets)
        assert sizes[y] == len(y)+min(n-t, n-len(y))
    for allowed in powers(range(n)):
        best = max(v for y, v in sizes.items() if y <= allowed)
        assert n-best == max(0, t-len(allowed))


if __name__ == '__main__':
    for a in range(3, 7):
        crown(a, a+1)
    print('Marked selection/colour checks:', installations())
    positions(4, 2)
    positions(5, 3)
    print('Class counts and position prices passed')
