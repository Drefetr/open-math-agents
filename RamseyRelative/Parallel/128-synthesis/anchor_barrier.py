"""Finite checks for AnchorBarrier. No Ramsey table or asymptotic inference."""
from itertools import combinations
from random import Random
from record_splits import conflicts, e, rank, subsets

rng = Random(151)


def cycle(vertices):
    return {e(x, y) for x, y in zip(vertices, vertices[1:] + vertices[:1])}


def neighbours(edges, selected):
    return set().union(*(a - selected for a in edges if a & selected))


def build(m, q, length):
    labels = set(range(m))
    pieces, edges = [], set()
    for x in range(m):
        for j in range(q+1):
            block = [(x, j, i) for i in range(length)]
            root = block[0]
            local = cycle(block)
            edges.update(e(x, y) for y in neighbours(local, {root}))
            if j:
                edges.update(e(y, root) for y in labels-{x})
            else:
                block.remove(root)
                local = {a for a in local if root not in a}
            edges.update(local)
            pieces.append((x, j, set(block)))
    pad = [('H', i) for i in range(length)]
    edges.update(cycle(pad))
    edges.add(e(pad[0], (0, 1, 1)))
    exterior = set(pad).union(*(a for _, _, a in pieces))
    assert conflicts(exterior | labels, edges) == edges
    return labels, exterior, edges, pieces, set(pad), pad[0]


def alpha(points, edges):
    return rank(points, {a for a in edges if a <= points})


def controls():
    for length in (2, 5):
        s = length//2
        b = list(range(length))
        for cut in subsets(b):
            assert 2*(s-alpha(set(b)-cut, cycle(b))) <= len(cut)
        labels, ext, edges, pieces, pad, bridge = build(3, 1, length)
        cap = (len(pieces)+1)*s

        def completion(selected, cut):
            available = ext-cut-neighbours(edges, selected)
            # Lower bound by avoiding the bridge endpoint, upper by ignoring edge.
            pieces_total = sum(alpha(a & available, edges) for _, _, a in pieces)
            return tuple(pieces_total+alpha(pad & available-extra, edges)
                         for extra in ({bridge}, set()))

        for selected in subsets(labels):
            lo, hi = completion(selected, set())
            assert lo == hi
            if len(selected) <= 1:
                assert hi + len(selected) == cap
            else:
                assert hi + 2*len(selected) <= cap
        for _ in range(160):
            cut = set(rng.sample(sorted(ext, key=str), rng.randrange(len(ext)+1)))
            u = len(cut-pad)
            loss = s-alpha(pad-cut-{bridge}, edges)
            assert 2*loss <= len(cut & pad)+1
            lo, _ = completion(labels, cut)
            assert 2*(cap-lo-loss) <= u+len(pieces)*(s+1)
            if length == 2:
                exact = alpha(ext-cut-neighbours(edges, labels), edges)
                assert lo <= exact <= completion(labels, cut)[1]


def rotating():
    # Small template for testing the installation, without the growth estimates.
    labels, ext, edges, pieces, _, _ = build(4, 2, 2)
    intact = [a for x, j, a in pieces if j and (x, j) != (0, 1)]
    template = [('Q', i) for i in range(5)]
    anchors = template[::2][:2]
    free = set(template)-set(anchors)
    graph = cycle(template)
    h, a = 2, len(anchors)
    j = (h+1)*a
    deleted = set().union(*intact[:j])
    kept = ext-deleted
    out = {g for g in edges | graph if g <= kept | free}
    reps = set()
    for i, anchor in enumerate(anchors):
        for k in range(h):
            label = (i*h+k) % len(labels)
            rep = ('copy', label)
            reps.add(rep)
            contacts = (neighbours(edges, {label}) & kept) | neighbours(graph, {anchor})
            out.update(e(rep, y) for y in contacts)
    vertices = kept | free | reps
    assert len(reps) == len(labels) == a*h
    assert conflicts(vertices, out) == out
    assert alpha(vertices, out) <= len(pieces)+1
    assert len(vertices)-len(ext | labels) == a*h+5-a-len(labels)-2*j


def bound():
    for _ in range(500):
        k, slope, a, u, v = (rng.randrange(1, 10**6) for _ in range(5))
        w = u+v
        if 2*w >= slope:
            t_scaled = min(k*slope, a*slope+u)
            assert t_scaled**2 <= (4*a*a+2*k)*w*slope


if __name__ == "__main__":
    controls()
    rotating()
    bound()
    print("AnchorBarrier: packet ranks, deletion bounds, rotating template and algebra passed")
