"""MinimumRecall checks. Only local pieces are enumerated.
The small model tests cut routing and support, not the large slopes (2).
"""
from random import Random
from record_splits import conflicts, e, safe, subsets

rng = Random(151)


def circulant(n, steps):
    v = set(range(n))
    g = {e(x, (x+i) % n) for i in steps for x in v}
    assert conflicts(v, g) == g
    family = [s for s in subsets(v) if safe(s, g)]
    alpha = max(map(len, family))
    tops = [s for s in family if len(s) == alpha]
    tau = next(len(s) for s in subsets(v) if all(s & t for t in tops))
    return v, g, family, tops, alpha, tau


def piece(v, g, tops, key, edges):
    names = {(key, x) for x in v}
    edges.update(frozenset((key, x) for x in p) for p in g)
    return names, [{(key, x) for x in s} for s in tops]


def cross(edges, a, b):
    edges.update(e(x, y) for x in a for y in b)


def actual_conflicts(points, graph):
    adj = {x: set() for x in points}
    for edge in graph:
        if edge <= points:
            x, y = edge
            adj[x].add(y)
            adj[y].add(x)
    bad = set()
    for x, row in adj.items():
        for y in row:
            tips = row & adj[y]
            if tips:
                bad.update(frozenset((x, y, z)) for z in tips)
            else:
                bad.add(e(x, y))
    return bad


def crossing():
    tests = stars = descents = 0
    for _ in range(32):
        v = set(range(7))
        g = set()
        for x in v:
            for y in range(x):
                common = {z for z in v-{x, y} if e(x, z) in g and e(y, z) in g}
                if rng.random() < .44 and safe(common, g):
                    g.add(e(x, y))
        if _ == 0:
            # Give both surviving spokes external tips and protect
            # an independent second label by a common neighbour.
            v = set(range(9))
            g = {e(a, b) for a, b in [(0, 1), (0, 2), (1, 2), (0, 3),
                 (3, 4), (3, 5), (0, 6), (2, 6), (5, 6), (1, 7),
                 (2, 7), (5, 7), (8, 6), (8, 7)]}
        bad = conflicts(v, g)
        assert bad == actual_conflicts(v, g)
        family = [t for t in subsets(v) if safe(t, bad)]
        c = max(map(len, family))
        tops = {s for s in family if len(s) == c}
        for j in ([{0, 4}] if len(v) == 9 else subsets(v)):
            if not all(s & j for s in tops):
                continue
            for p in g:
                if len(p & j) != 1:
                    continue
                x, z = next(iter(p & j)), next(iter(p-j))
                h = g-{p}
                star = safe(j, g) and p not in bad
                if star:
                    for y in j-{x}:
                        if not any(e(x, a) in h and e(y, a) in h for a in v-{x, y}):
                            h.add(e(x, y))
                lost = actual_conflicts(v, h)
                if all(len(t & j) == 1 for t in tops):
                    assert all(len(t) <= c or not safe(t, lost) for t in subsets(v))
                    descents += 1
                for t in subsets(v):
                    if len(t) != c+1 or not safe(t, lost):
                        continue
                    assert p <= t and t-{x} in tops and t-{z} in tops
                    assert (t-p) & j
                    tests += 1
                    if star:
                        assert any(e(x, a) in g and e(y, a) in g for y in (t-p) & j
                                   for a in v-{x, y, z})
                        stars += 1
    assert tests and stars and descents
    print("exchanges, protected stars, cap-preserving erasures:", tests, stars, descents)


def routing():
    v, g, _, tops, s, tau = circulant(13, (1, 5))
    assert (s, tau) == (4, 5)
    f, fg, choices, _, r, ftau = circulant(5, (1,))
    m, q = 2, 6
    assert m < ftau and tau > r+1
    labels = set(range(m))
    graph = set(fg)
    # Label names use strings to keep F disjoint.
    label = {i: "label"+str(i) for i in labels}
    j = set(label.values())
    vertices = f | j
    helpers, w = [], set()
    for i in range(4):
        key = ("H", i)
        copies, opts = piece(v, g, tops, key, graph)
        vertices |= copies
        helpers.append(opts)
        w.add((key, 0))
    graph.add(e((("H", 0), 0), 0))
    modules = []
    for x in labels:
        for i in range(q+1):
            sides = []
            for side in range(2):
                key = (x, i, side)
                points, opts = piece(v, g, tops, key, graph)
                vertices |= points
                root = (key, 0)
                row = {(key, y) for y in v-{0} if e(0, y) in g}
                cross(graph, row, w | {label[x]})
                cross(graph, {root}, j-{label[x]})
                sides.append((points, opts, root, row))
            cross(graph, sides[0][3], sides[1][3])
            modules.append((x, sides))

    bad = conflicts(vertices, graph)
    assert sum(len(a) == 3 for a in bad) == len(modules)*16*(len(w)+1)
    c = r+(2*len(modules)+len(helpers))*s+1
    assert len(w) > r+1 and tau > 1+max(m, r+1)

    def witness(removed, left, after):
        survivors = {x for x in labels if label[x] not in removed}
        if after:
            assert not survivors
            chosen = None
        else:
            spoiled = {x for x, sides in modules
                       if all(a[0] & removed for a in sides)}
            chosen = min(survivors-spoiled)
        t = set(max((a for a in choices if a <= left-removed), key=len))
        for opts in helpers:
            t |= next(a for a in opts if not a & (removed | w))
        for x, sides in modules:
            index = None
            if x == chosen:
                index = next(i for i, a in enumerate(sides) if not a[0] & removed)
            for i, (_, opts, root, _) in enumerate(sides):
                t |= next(a for a in opts if not a & removed
                          and (x == chosen or root not in a)
                          and (index != i or root in a))
        if chosen is not None:
            t.add(label[chosen])
        assert not t & removed
        assert safe(t, actual_conflicts(vertices-removed-(f-left), graph))
        assert len(t) == c-r-1+max(len(a) for a in choices if a <= left-removed) + (not after)

    for _ in range(65):
        removed = set(rng.sample(sorted(vertices, key=str), m))
        if removed != j:
            witness(removed, f, False)
        witness(j | set(rng.sample(sorted(vertices-j, key=str), r+1)), f, True)
    for x in labels:
        witness(j-{label[x]}, f, False)
    visits = 0

    def follow(left):
        nonlocal visits
        visits += 1
        witness(j, left, True)
        if not left:
            return
        a = max(len(t) for t in choices if t <= left)
        bases = [t for t in choices if t <= left and len(t) == a]
        cuts = [d for d in subsets(left) if all(d & t for t in bases)]
        for d in cuts:
            if len(d) == len(cuts[0]):
                assert len(d) < tau-1
                follow(left-d)
    follow(f)
    # Loss of the last tip really changes the status of a crossing edge.
    x, sides = modules[0]
    edge = e(*(next(iter(side[3])) for side in sides))
    assert edge not in actual_conflicts(vertices-j, graph)
    assert edge in actual_conflicts(vertices-j-w, graph)
    assert edge not in actual_conflicts(vertices-(j-{label[x]})-w, graph)
    print("model vertices, minimum chain visits, cap:", len(vertices), visits, c)


def arithmetic():
    # Check the two branches in the rooted-side bound with integer losses.
    count = 0
    for _ in range(10000):
        m = rng.randrange(2, 100)
        r = rng.randrange(m, 1000)
        l = 16*(m+r+2)
        size = rng.randrange(l, 100*l)
        a, b = sorted(rng.randrange(size+1) for _ in range(2))
        degree = rng.randrange(l-1, size+1)
        other = (a+1)//l + (b+1)//l
        own = a+b//l if a < degree else (a+degree)//l + (b+degree)//l
        assert 8*(own+(m-1)*other) <= 5*(a+b)
        q = 2*(r+1)
        h = rng.randrange(r+1)
        count_labels = rng.randrange(2, m+1)
        assert h*count_labels <= q*count_labels+1
        count += 1
    print("integer loss checks:", count)


def profile():
    # Independent check of positive and zero margins on local F pieces.
    for n, steps, m in [(13, (1, 5), 4), (5, (1,), 2)]:
        v, _, family, _, r, tau = circulant(n, steps)
        assert tau > m
        scores = [m*(r-max(len(s) for s in family if not s & y))-len(y)
                  for y in subsets(v)]
        assert max(scores) == max(0, m*r-n)
        print("F order, m, best gain:", n, m, max(scores))


if __name__ == "__main__":
    crossing()
    routing()
    arithmetic()
    profile()
