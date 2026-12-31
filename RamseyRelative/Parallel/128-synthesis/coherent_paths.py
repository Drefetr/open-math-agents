"""Small exact tests for CoherentPaths.md."""
from networkx import DiGraph, maximum_flow_value
from cut_rewiring import edge, powers, safe, conflicts
from variable_copies import independent


def matching(labels, requests, pairs):
    g = DiGraph()
    g.add_nodes_from(["s", "z"])
    for i, h in enumerate(requests):
        g.add_edge("s", ("i", i), capacity=h)
    for i, y in pairs:
        g.add_edge(("i", i), ("y", y), capacity=sum(requests)+1)
        g.add_edge(("y", y), "z", capacity=1)
    return maximum_flow_value(g, "s", "z")


def check(v, edges, top, labels, h, choose, bare=True, all_covers=False):
    bad = conflicts(v, edges)
    assert not bare or bad == edges
    sets = independent(v, edges) if bare else safe(v, edges)
    lookup = set(sets)
    cap = max(map(len, sets))
    assert top in lookup
    owner = {x: i for i, group in enumerate(labels) for x in group}
    pairs, pooled = set(), set()
    paths = []
    for s in sets:
        if any(s | {x} in lookup for x in v-s):
            continue
        a = {i for i, group in enumerate(labels) if group <= s}
        want = sum(h[i] for i in a)+len(s)-cap
        if want <= 0:
            continue
        blocks, routes = choose(s, a, want)
        assert len(routes) == want
        restored = {t: i for i, block in blocks.items() for t in block}
        assert len(restored) == sum(len(labels[i])+h[i] for i in a)
        assert set(restored) <= top-s
        for i in a:
            assert len(blocks[i]) == len(labels[i])+h[i]
            assert all(edge(x, t) in edges for x in labels[i] for t in blocks[i])
        permitted = set()
        for clique in bad:
            if clique <= s | set(restored):
                t, y = min(clique & restored.keys()), min(clique & (s-top))
                if restored[t] != owner.get(y):
                    permitted.add((t, y))
                    if y not in owner:
                        pooled.add((restored[t], y))
        # Check the local cut bound for all source-side choices.
        for b in powers(a):
            pts = {t for t in restored if restored[t] in b}
            for kept in powers(pts):
                paid = {y for t, y in permitted if t in kept and owner.get(y) not in b}
                assert sum(h[i] for i in a-b)+len(pts-kept)+len(paid) >= want
        used = set()
        for start, token, steps in routes:
            assert start in a and 0 <= token < h[start]
            resources = {("unit", start, token)}
            i = start
            for t, y in steps:
                assert (t, y) in permitted and restored[t] == i
                resources.update([("point", i, t), ("entry", y)])
                i = owner.get(y)
            assert i is None and len(resources) == 1+2*len(steps)
            assert not used & resources
            used.update(resources)
            paths.append(resources)
            pairs.add((start, y))
    f = matching(labels, h, pairs)
    gap = 0
    for b in powers(range(len(labels))):
        paid = {y for i, y in pairs if i in b}
        gain = sum(h[i] for i in b)-len(paid)
        gap = max(gap, gain)
        assert max(len(s-paid)+sum(h[i] for i in b if labels[i] <= s)
                   for s in sets) <= cap
    assert gap == sum(h)-f
    if all_covers:
        for cover in powers(set().union(*paths)):
            if any(not p & cover for p in paths):
                continue
            sizes = [len(group)+req for group, req in zip(labels, h)]
            deleted = set()
            for kind, x, *_ in cover:
                if kind == "entry" and x not in owner:
                    deleted.add(x)
                else:
                    sizes[owner[x] if kind == "entry" else x] -= 1
            for s in sets:
                assert len(s-set(owner)-deleted)+sum(max(0, sizes[i]) for i in range(len(h))
                                                     if labels[i] <= s) <= cap
    return cap, f, matching(labels, h, pooled)


def common(p):
    top = set(range(2*p+1))
    labels = [{2*p+1+i} for i in range(p)]
    y = 4*p+1
    e = {edge(0, y)}
    for i, group in enumerate(labels):
        x, = group
        z = 3*p+1+i
        e.add(edge(x, 0))
        for t in (2*i+1, 2*i+2):
            e.update([edge(x, t), edge(z, t)])
        e.update(edge(z, next(iter(labels[j]))) for j in range(p) if j != i)
    def choose(s, a, want):
        i, = a
        return {i: {0, 2*i+1}}, [(i, 0, [(0, y)])]
    assert check(set(range(y+1)), e, top, labels, [1]*p, choose,
                 all_covers=p == 2) == (2*p+1, 1, p)
    # Install the output rather than only testing the weight inequalities.
    out = set(range(y+p))
    new = {z for z in e if y not in z}
    for i, group in enumerate(labels):
        x, = group
        new.update(edge(y+i, v) for v in range(y) if edge(x, v) in e)
    assert max(map(len, independent(out, new))) == len(top)


def relay():
    # The two labels use 0,1 and 2,3. Label 5 relays a path from label 4.
    edges = {edge(4, 0), edge(4, 1), edge(5, 1), edge(5, 2), edge(5, 3),
             edge(6, 2), edge(7, 3)}
    def choose(s, a, want):
        if a == {1}:
            return {1: {2, 3}}, [(1, 0, [(3, 7)])]
        return ({0: {0, 1}, 1: {2, 3}},
                [(0, 0, [(1, 5), (2, 6)]), (1, 0, [(3, 7)])])
    assert check(set(range(8)), edges, set(range(4)), [{4}, {5}],
                 [1, 1], choose, all_covers=True) == (4, 2, 1)


def triangles():
    edges = {edge(0, 1), edge(2, 3)}
    for i, row in ((4, range(4)), (5, (0, 1)), (6, (2, 3))):
        edges.update(edge(i, x) for x in row)
    def choose(s, a, want):
        omitted = set(range(4))-s
        return {0: omitted}, [(0, 0, [(min(omitted), 5)])]
    assert check(set(range(7)), edges, set(range(4)), [{4}], [1], choose,
                 bare=False, all_covers=True) == (5, 1, 1)


if __name__ == "__main__":
    for p in range(2, 5):
        common(p)
    relay()
    triangles()
    print("Local cuts, path payments, common terminals and actual output ranks passed.")
