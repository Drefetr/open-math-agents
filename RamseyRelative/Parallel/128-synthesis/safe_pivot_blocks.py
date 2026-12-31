"""Small graph controls for SafePivotBlocks.md."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, rank, safe
from cover_anchors import alpha


def equivalence(v, g, pivots, deleted):
    h = v - pivots - deleted
    bad = conflicts(v, g)
    ext = {e for e in g if e <= h}
    choices = safe(h, ext)
    assert not any(c <= pivots for c in bad)
    variables = {(i, x) for i in pivots for x in h if edge(i, x) in g}
    clauses = []
    for c in bad:
        a, b = c & pivots, c & h
        if not a or not b or c & deleted:
            continue
        if len(b) == 2 and not any(all(edge(z, x) in ext for x in b)
                                   for z in h-b):
            continue
        clauses.append({(i, x) for i in a for x in b})
    for picked in powers(variables):
        valid = True
        for s in choices:
            returned = pivots - {i for i, x in picked if x in s}
            if any(c <= s | returned for c in bad):
                valid = False
                break
        assert valid == all(picked & clause for clause in clauses)
    return len(clauses)


def auxiliary(b, offset):
    n, jumps, anchors = {1: (2, (1,), [0]),
                         2: (5, (1,), [0, 2]),
                         3: (8, (1, 4), [0, 2, 5])}[b]
    v = set(range(offset, offset+n))
    f = {edge(i, offset+(i-offset+j) % n) for i in v for j in jumps}
    labels = [offset+i for i in anchors]
    assert conflicts(v, f) == f and alpha(v, f) == b
    assert not any(e <= set(labels) for e in f)
    return v, f, labels


def example(shared):
    s = 2 if shared else 1
    p = set(range(2*s))
    leaves = {i+4 for i in p}
    tips = {8} if shared else {8+i for i in range(s)}
    h = leaves | tips
    g = {edge(i, i+4) for i in p}
    rows = {i: {i+4} for i in p}
    for j in range(s):
        tip = 8 if shared else 8+j
        g.update({edge(2*j, 2*j+1), edge(2*j, tip), edge(2*j+1, tip)})
        rows[2*j].add(tip)
    assert equivalence(h | p, g, p, set()) == 3*s
    assert rank(h | p, g) == len(h)
    blocks = [[0, 1, 3], [2]] if shared else [[0, 1]]
    if shared:
        assert all(len(a) >= 2 for a in powers(p)
                   if all(a & {2*j, 2*j+1} for j in range(s)))
    out, edges = set(h), set()
    for j, block in enumerate(blocks):
        assert all(not rows[i] & rows[k] for i, k in combinations(block, 2))
        v, f, labels = auxiliary(len(block), 20+10*j)
        tail = v - set(labels)
        out.update(tail)
        edges.update(e for e in f if e <= tail)
        for i, a in zip(block, labels):
            edges.update(edge(y, x) for y in tail if edge(a, y) in f
                         for x in rows[i])
    assert conflicts(out, edges) == edges
    assert alpha(out, edges) == len(h)
    gain = len(out) - len(h | p)
    assert gain == (2 if shared else 1)
    print("Blocks", blocks, "gain", gain, "cap", len(h))


if __name__ == "__main__":
    # The pivot triangle at 0 loses its exterior pair after removal of 3.
    graph = {edge(0, 1), edge(0, 2), edge(1, 2), edge(1, 3), edge(2, 3)}
    assert equivalence(set(range(4)), graph, {0}, set()) == 1
    assert equivalence(set(range(4)), graph, {0}, {3}) == 0
    # Return 0 unconditionally. Singleton 1 owns tip 2 and leaf 3.
    host = {edge(0, 1), edge(0, 2), edge(1, 2), edge(1, 3)}
    assert rank(set(range(4)), host) == 3
    assert rank({2, 3, 4}, {edge(4, 2), edge(4, 3)}) == 2
    example(False)
    example(True)
