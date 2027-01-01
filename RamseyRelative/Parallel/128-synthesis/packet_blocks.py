"""Small structural tests for PacketBlocks, not order endpoint searches."""
from itertools import combinations
from record_splits import e, pairs, safe, subsets, conflicts
from target_rows import moves


def cycle(n, steps):
    return {e(i, (i+d) % n) for d in steps for i in range(n)}


def template():
    edges = cycle(13, [1, 5])
    v = set(range(13))
    assert conflicts(v, edges) == edges
    top = max((s for s in subsets(v) if safe(s, edges)), key=len)
    assert len(top) == 4
    req = {x: {i for i, u in enumerate(sorted(top)) if e(x, u) in edges}
           for x in v-top}
    kept = {a for a in edges if not a & top}
    for i, j in kept:
        assert not req[i] & req[j]
    for s in subsets(v-top):
        if safe(s, kept):
            assert len(set().union(*(req[i] for i in s))) >= len(s)
    return req, kept


def column_graph():
    # Two groups of four, and a seed in column zero. A column uses a
    # pentagon of index points and one private index per label.
    base = cycle(17, [1, 2, 4, 8])
    tri = conflicts(set(range(17)), base)
    assert len(tri) == 68 and not list(moves(tri, {e(0, 1)}))
    edges, tops, assigned = set(), set(), {}
    for col in range(4):
        for pos in range(17):
            edges.update(e((col, pos, i), (col, pos, (i+1) % 5))
                         for i in range(5))
            tops.update((col, pos, i) for i in [0, 2])
        for k, j in enumerate([3, 4, 1]):
            edges.update(e((col, a, j), (col, b, j)) for a, b in base)
            if k == 2 and col:
                continue
            name = 4*k+col
            assigned[name] = e((col, 0, j), (col, 1, j))
            edges.update(e(name, v) for v in assigned[name])
    return edges, tops, assigned


def private(labels, q):
    edges, contact = set(), {}
    for i in labels:
        for k in range(q+1):
            z, w = ("z", i, k), ("w", i, k)
            contact[z], contact[w] = labels-{i}, {i}
            edges.add(e(z, w))
            edges.update(e(z, j) for j in labels-{i})
            edges.add(e(w, i))
    assert conflicts(set(contact) | labels, edges) == edges
    best = {}
    for s in subsets(labels):
        best[s] = len(s)+sum(not (contact[z] & s and contact[w] & s)
                            for z, w in edges if {z, w} <= contact.keys())
    cap = max(best.values())
    for a in subsets(labels):
        assert cap-max(b for s, b in best.items() if a <= s) == (
            0 if len(a) <= 1 else q*len(a)+1)
    return edges, contact


def experiment():
    q, x = 2, 8
    g, top, assigned = column_graph()
    labels = set(assigned)
    pe, contact = private(labels, q)
    g |= pe
    v = set().union(*g)
    original = conflicts(v, g)
    assert safe(top | labels, original)
    assert sum(len(a) == 3 for a in original) == 4*3*68+len(labels)
    assert all(w in original for w in g if w <= v-labels and
               all(isinstance(a[0], int) for a in w) and
               len({a[2] for a in w}) == 2)
    # Clear one seed, leaving interactions across groups.
    deleted = {x, next(iter(assigned[x]))} | {
        y for y in contact if y[0] == "z" or y[1] == x}
    h = v-deleted
    hg = {a for a in g if a <= h}
    bad = conflicts(h, hg)
    assert all(any(b <= w-{x} for b in bad)
               for w in original if w <= h | {x})
    ext = h-labels
    rows = {i: {y for y in ext if e(i, y) in hg} for i in labels-{x}}
    assert any(a in hg for a in (e(y, z) for y in rows[0] for z in rows[4]))
    req, kept = template()
    sites, out = {}, {a for a in hg if a <= ext}
    for copy in range(q+1):
        for group in range(2):
            lookup = {i: ("site", copy, group, i) for i in req}
            out.update(e(lookup[i], lookup[j]) for i, j in kept)
            for i, name in lookup.items():
                sites[name] = {4*group+j for j in req[i]}
                out.update(e(name, y) for j in sites[name] for y in rows[j])
    final = conflicts(ext | sites.keys(), out)
    assert len(ext)+len(sites) == len(v)-len(deleted)+q*8+(q+1)*2*(9-4)
    assert all(a in final for a in out if a <= sites.keys())
    assert all(a in final for a in bad if a <= ext)
    for name, requests in sites.items():
        for w in bad:
            if w & requests:
                assert (w-requests) | {name} in final
    print(len(sites), "sites, simultaneous exterior and request conflicts passed")


def paths():
    labels = set(range(4))
    v = set(range(9))
    g = {e(a, b) for a, b in [(0, 4), (1, 4), (1, 5), (5, 6), (6, 2),
                               (0, 7), (7, 8), (8, 3), (2, 7)]}
    groups = [{0, 1, 2}, {0, 3}, {1, 2}]
    row = {x: {y for y in v-labels if e(x, y) in g} for x in labels}
    records = set()
    for block in groups:
        for a, b in combinations(block, 2):
            records.update(frozenset((u, w)) for u in row[a] for w in row[b]
                           if u == w or e(u, w) in g)
    for z in subsets(v-labels):
        assert all(z & r for r in records) == all(
            u != w and e(u, w) not in g for block in groups
            for a, b in combinations(block, 2) for u in row[a]-z for w in row[b]-z)
    print("common path bill passed")


if __name__ == "__main__":
    experiment()
    paths()
