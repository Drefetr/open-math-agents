"""Local controls for Tight.md. Only standard Python is required."""
from itertools import combinations, product
from wing_rules import arcs

if not __debug__:
    raise RuntimeError("Enable assertions")


def subsets(s):
    for k in range(len(s)+1):
        for t in combinations(s, k):
            yield set(t)


def independent(s, edges):
    return not any({a, b} <= s for a, b in edges)


def projection():
    left, right = set(range(3)), set(range(3, 6))
    pairs = {(i, i+3) for i in left}
    vertices = left | right
    tests = hits = 0
    for extra in subsets(set(product(left, right))-pairs):
        edges = pairs | extra
        tops = [set(t) for t in combinations(vertices, 3) if independent(set(t), edges)]
        for f in subsets(vertices):
            if not independent(f, edges):
                continue
            tests += 1
            if all(f & t for t in tops):
                hits += 1
                assert extra
                reached = f & left
                for _ in vertices:
                    reached |= {a for a, b in edges if b in reached}
                    reached |= {b for a, b in edges if a in reached}
                assert reached & f & right
    assert hits
    print("bipartite tests", tests, "independent blockers", hits)


def double():
    # Matching with two tips, two fixed labels g,h and an incoming witness w.
    v, z, t, g, h, w = range(6, 12)
    p = set(range(6))
    core = {v, z, t, g, h}
    adj = [set() for _ in range(12)]
    for i, ns in [(0, {1}), (2, {3}), (4, {5}), (v, p), (z, {0, 1, 2, 3}),
                  (t, {2, 3, 4, 5}), (g, {4}), (h, {5}), (w, {0, z, 4, 5, g, h})]:
        for j in ns:
            adj[i].add(j)
            adj[j].add(i)
    # The contact edges 4g and 5h are marked by w in the host.
    for a in range(12):
        for b in adj[a]:
            tips = adj[a] & adj[b]
            assert tips and all(not (adj[c] & tips) for c in tips)
    def safe(s):
        return all(not (adj[a] & adj[b] & s) for a in s for b in adj[a] & s)
    cap = max(len(s) for s in subsets(range(12)) if safe(s))
    assert cap == 8
    assert safe(p | {g, h}) and safe(core | {w})
    tops = [core | set(i) for i in product((0, 1), (2, 3), (4, 5))]
    assert all(safe(s) and not safe(s | {w}) for s in tops)
    assert adj[w] & adj[4] & core == {g}
    assert adj[w] & adj[5] & core == {h}
    print("double blocker", len(tops), "tops, safe maximum", cap)


def walks():
    # Edges 0,1 are spokes, 2 is their base.
    splits = [s for s in subsets(range(3)) if 0 < len(s) < 3]
    count = 0
    for a, b in product(splits, repeat=2):
        steps = arcs(a, b)
        if (0, 2) in steps and (2, 1) in steps:
            assert len(a ^ b) == 3
            for side in a, b:
                assert (0 in side) == (1 in side) != (2 in side)
        for i, j in steps:
            assert (i in b) != (j in b)
            count += 1
    print("sign reversing arcs", count)


if __name__ == "__main__":
    projection()
    double()
    walks()
