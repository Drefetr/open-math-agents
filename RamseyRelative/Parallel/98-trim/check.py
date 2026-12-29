"""Independent finite controls for 98. Run with python3 -B, assertions enabled."""

from itertools import combinations, combinations_with_replacement
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def pairs(vertices):
    return combinations(sorted(vertices), 2)


def subsets(vertices):
    for size in range(len(vertices) + 1):
        for choice in combinations(sorted(vertices), size):
            yield frozenset(choice)


def adj(edges, v):
    return {b if v == a else a for a, b in edges if v in (a, b)}


def induced(edges, vertices):
    return {(a, b) for a, b in edges if a in vertices and b in vertices}


def marks(edges):
    return {(a, b) for a, b in edges if adj(edges, a) & adj(edges, b)}


def forbidden(edges):
    triangles = {frozenset((a, b, c)) for a, b in edges
                 for c in adj(edges, a) & adj(edges, b)}
    return triangles | {frozenset(e) for e in edges - marks(edges)}


def safe_sets(vertices, edges):
    conflicts = forbidden(edges)
    return {s for s in subsets(vertices) if not any(c <= s for c in conflicts)}


def components(vertices, edges):
    unseen = set(vertices)
    while unseen:
        a, b = {unseen.pop()}, set()
        stack = list(a)
        odd = False
        while stack:
            v = stack.pop()
            same, opp = (a, b) if v in a else (b, a)
            for w in adj(edges, v):
                if w in same:
                    odd = True
                if w in unseen:
                    unseen.remove(w)
                    opp.add(w)
                    stack.append(w)
        yield odd, a, b


def bipartite(vertices, edges):
    return not any(odd for odd, _, _ in components(vertices, edges))


def erase(edges, pos, neg):
    assert pos.isdisjoint(neg) and pos | neg <= marks(edges)
    for a, b in pos | neg:
        for c in adj(edges, a) & adj(edges, b):
            tri = set(pairs([a, b, c]))
            assert tri & pos and tri & neg
    result = edges - pos
    assert neg.isdisjoint(marks(result))
    assert edges - marks(edges) <= result - marks(result)
    return result


def edge(x, y):
    return tuple(sorted((x, y)))


def strip(edges, root, old, supported):
    row = adj(edges, root)
    link = induced(edges, row)
    active = link & marks(induced(edges, old)) if supported else link
    pos, neg, keep = set(), set(), set()
    for odd, a, b in components(row, active):
        if odd:
            keep |= a | b
        else:
            neg.update(edge(root, x) for x in a if adj(link, x))
            pos.update(edge(root, x) for x in b)
    for x, y in link - active:
        spokes = {edge(root, x), edge(root, y)}
        if spokes & pos and not spokes & neg:
            neg.add((x, y))
        if spokes & neg and not spokes & pos:
            pos.add((x, y))
    result = erase(edges, pos, neg)
    assert adj(marks(result), root) == keep
    return result


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def test_small():
    n = 5
    vertices = set(range(n))
    count = strips = means = strict = 0
    for edges in subsets(list(pairs(vertices))):
        if any(len(induced(edges, u)) == 6 for u in combinations(vertices, 4)):
            continue
        count += 1
        before = safe_sets(vertices, edges)
        for root in vertices:
            for supported in (False, True):
                after = strip(edges, root, vertices - {root}, supported)
                assert safe_sets(vertices, after) <= before
                strips += 1
        cs = [len(adj(edges, a) & adj(edges, b)) for a, b in marks(edges)]
        for s in range(n + 1):
            total = sum(choose(n-2, s) - choose(n-2-c, s-c) for c in cs)
            exact = [len(marks(induced(edges, left)))
                     for left in combinations(vertices, n-s)]
            assert total == sum(exact)
            assert min(exact) * comb(n, s) <= total
            strict += min(exact) * comb(n, s) < total
            means += 1
    print("K4-free graphs / strip checks / means / strict best trims",
          count, strips, means, strict)


def cycle(n, offset=0):
    return {edge(i + offset, (i+1) % n + offset) for i in range(n)}


def test_links():
    # A shortest odd cycle is chordless. Fix its cyclic order and label
    # the at most two extra points last. Cover C7 separately.
    count = 0
    survivors = set()
    for n, length in ((5, 5), (6, 5), (7, 5), (7, 7)):
        vertices = set(range(n))
        for rest in subsets([e for e in pairs(vertices) if max(e) >= length]):
            edges = cycle(length) | rest
            if any(adj(edges, a) & adj(edges, b) for a, b in edges):
                continue
            count += 1
            good = {v for v in vertices if bipartite(vertices - {v},
                    induced(edges, vertices - {v}))}
            assert good
            for p in vertices:
                row = adj(edges, p)
                if len(row) >= 2 and good.isdisjoint(row):
                    survivors.add((len(row), tuple(sorted(len(adj(edges, v)) for v in row))))
    assert survivors == {(2, (3, 3)), (4, (2, 2, 2, 2))}
    print("link extensions / surviving local types", count, sorted(survivors))


def test_joint():
    # Three roots, two disjoint pentagons and a common exterior witness.
    # Vary how much of each cycle it supports. Site edges are irrelevant
    # to marks and are omitted. Traces use one representative per group.
    old = set(range(11))
    roots = {11, 12, 13}
    base = cycle(5) | cycle(5, 5)
    spokes = {(v, 11 + v//5) for v in range(10)}
    cases = 0
    for contacts in (set(), {0, 1, 2, 3, 5, 6}, set(range(5)), set(range(10))):
        initial = base | {(v, 10) for v in contacts} | spokes
        before = safe_sets(old | roots, initial)
        for supported in (False, True):
            graph = initial
            for p in sorted(roots):
                graph = strip(graph, p, old, supported)
            assert safe_sets(old | roots, graph) <= before
            for copies in (2, 3):
                sites = {p: {p + 3*i for i in range(copies)} for p in roots}
                expanded = induced(graph, old) | {
                    (v, c) for p in roots for c in sites[p] for v in adj(graph, p)}
                old_marks = marks(induced(graph, old))
                for p in roots:
                    old_marks |= induced(graph, adj(graph, p))
                k = sum(len(adj(marks(graph), p)) for p in roots)
                assert induced(marks(expanded), old) == old_marks
                assert len(marks(expanded)) == len(marks(graph)) + (copies-1)*k
                for s in range(copies + 1):
                    removed = set(sorted(sites[11])[:s])
                    trimmed = {e for e in expanded if removed.isdisjoint(e)}
                    debit = s * len(adj(marks(graph), 11))
                    if s == copies:
                        debit += len(induced(graph, adj(graph, 11))
                                     - marks(induced(graph, old)))
                    assert len(marks(expanded)) - len(marks(trimmed)) == debit
                    cases += 1
        smaller = induced(initial, (old | roots) - {10})
        for p in sorted(roots):
            smaller = strip(smaller, p, old - {10}, True)
        assert not marks(smaller)
        assert safe_sets((old | roots) - {10}, smaller) <= before
    print("copy and last-support checks", cases)


F = (0, 5, 10, 14, 17, 21, 24, 28, 31, 34, 38, 41, 45, 48, 51, 55, 58)


def degrees(extra, length, cap):
    if extra == 0:
        yield (6,) * length
    elif length:
        for i in range(min(extra, cap), 0, -1):
            for tail in degrees(extra-i, length-1, i):
                yield (6+i,) + tail


def q(n):
    return 1 + (n-1)**2 // 4


def test_density():
    # Do not reduce to the largest m, the smallest h, a concentrated
    # degree sequence or an endpoint of the b interval.
    checks = 0
    for a in range(3, 17):
        assert F[a] <= F[a-1] + 4
        for m in range(F[a-1], F[a]):
            for b in range(7, 2*m-6*a+1):
                excess = 2*m-6*a-b
                for ds in degrees(excess, a, excess):
                    if 5*ds.count(6) > m:
                        continue
                    assert sum(ds) == 2*m-b
                    # Directly vary the largest exterior group and t_1.
                    mixed = max(2*i + min(q(b)-i, b*u//4)
                                for u in range(1, b+1)
                                for i in range(1 + min(b-u, 2*b//3)))
                    assert sum(map(q, ds)) + mixed < 3*m
                    checks += 1
    print("degree profiles ruled out after preliminary inequalities", checks)


def test_floors():
    # Each claimed floor has an attaining arithmetic tuple. Enumerate
    # every sorted tuple up to that sum, including inactive rows.
    for x, expected in enumerate((20, 20, 18, 17)):
        rows = (0, *range(5, expected+1))
        def feasible(p):
            return 5*sum(p) - 2*(3-x)*max(p) >= (
                5*(13+x) + sum(max(0, v-5) for v in p))
        best = min(sum(p) for p in combinations_with_replacement(rows, 4)
                   if sum(p) <= expected and feasible(p))
        assert best == expected
    print("ordinary floors", 20, 20, 18, 17)
    for x, bounds in ((2, (51, 32, 28, 31)), (3, (28, 26, 24, 23))):
        for r, bound in enumerate(bounds, 1):
            def payable(p):
                debit = 0
                if x == 2:
                    debit = max(max(p), 10 if min(p) <= 9 else 0,
                                20 if min(p) <= 7 else 0)
                return 2*sum(p) >= F[13+x-r] + debit
            best = min(sum(p) for p in combinations_with_replacement(range(5, bound+1), r)
                       if sum(p) <= bound and payable(p))
            assert best == bound
        print("joint floors, x =", x, bounds)


if __name__ == "__main__":
    test_small()
    test_links()
    test_joint()
    test_density()
    test_floors()
