"""Independent controls for the transitive seven-copy merge, Python 3.

Pass the 60-line zero-one adjacency matrix as the sole argument.
This checks the input cap, exterior trace tests and actual output structure.
The cap of the full output follows from the merge lemma.
"""
from itertools import combinations, product
from pathlib import Path
import sys

EDGES = [(33, 57), (25, 31), (36, 45), (14, 15), (4, 55), (0, 53), (3, 12)]
ANCHORS = {1, 17, 28, 43, 50}
ROWS = [({43}, {50}), ({28}, {39, 50}), ({50}, {28}), ({17}, {1, 29}),
        ({9, 17}, {1}), ({43}, {1, 17}), ({17}, {1})]
LOCAL = [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (2, 3), (4, 5)]
CROSS = [(0, 3), (1, 2), (2, 0), (3, 1)]
TRIPLES = [{0, 3, 4}, {1, 2, 5}]


def simple_triangle_free(g):
    for x, row in g.items():
        assert x not in row
        for y in row:
            assert x in g[y] and row.isdisjoint(g[y])


def independent(g, row):
    return all(row.isdisjoint(g[x]) for x in row)


def exposed(g, pairs, anchors, cap):
    ends = {v for e in pairs for v in e}
    assert len(ends) == 2 * len(pairs)
    assert len(anchors) == cap - len(pairs) and independent(g, anchors)
    assert not ends & anchors
    for u, v in pairs:
        assert g[u] & (ends | anchors) == {v}
        assert g[v] & (ends | anchors) == {u}
    return set(g) - ends


def load(path):
    matrix = Path(path).read_text().splitlines()
    assert len(matrix) == 60 and all(len(s) == 60 and set(s) <= set('01') for s in matrix)
    g = {x: {y for y, c in enumerate(row) if c == '1'} for x, row in enumerate(matrix)}
    simple_triangle_free(g)

    # Choose successive least elements of the independent set.
    def too_large(p, needed):
        if needed == 0:
            return True
        while len(p) >= needed:
            x = min(p)
            p.remove(x)
            if too_large(p - g[x], needed - 1):
                return True
        return False

    assert not too_large(set(g), 13)
    assert independent(g, ANCHORS | {u for u, _ in EDGES})
    print('G60 triangle-free, alpha 12')
    return g


def traces(g, pairs, y, rows):
    """Enumerate exterior selections and give each all compatible endpoints."""
    e = exposed(g, pairs, y, 12)
    total = tight = 0
    for i, (u, v) in enumerate(pairs):
        free = e - g[u] - g[v]
        assert rows[i][0].isdisjoint(rows[i][1])
        for side, row in enumerate(rows[i]):
            assert row <= free and independent(g, row)
            offered = set()
            for j, pair in enumerate(pairs):
                if j != i:
                    a = side if i < j else 1 - side
                    offered.add(pair[a])
                    assert row.isdisjoint(g[pair[1-a]])

            def visit(p, available, size):
                nonlocal total, tight
                total += 1
                assert size + len(available) <= 10
                tight += size + len(available) == 10
                while p:
                    x = p.pop()
                    visit(p - g[x], available - g[x], size + 1)

            visit(free - row, offered, 0)
    return e, total, tight


def local_checks():
    # Each side contributes at most one ordinary endpoint to a copy.
    choices = []
    for mask in range(64):
        s = {i for i in range(6) if mask >> i & 1}
        if any(a in s and b in s for a, b in LOCAL):
            continue
        choices.append(s)
        if len(s) >= 3:
            assert s in TRIPLES
            t = TRIPLES.index(s)
            assert {t, 3-t, 4+t} <= s  # left, redirect, and both right rows
        else:
            assert len(s) <= bool(s & {0, 1, 4, 5}) + bool(s & {2, 3, 4, 5})
    hist = [0] * 6
    forced = [0] * 4
    for p, q in product(choices, repeat=2):
        if any(a in p and b in q for a, b in CROSS):
            continue
        assert not (p in TRIPLES and q in TRIPLES)
        hist[len(p) + len(q)] += 1
        for rev, (first, other) in enumerate(((p, q), (q, p))):
            if first in TRIPLES:
                side = TRIPLES.index(first)
                allowed = side ^ rev
                need = len(other) - bool(other & {0, 1, 4, 5})
                assert 0 <= need <= 1
                if need:
                    assert other & {2 + allowed, 4 + allowed}
                    forced[2*rev + side] += 1
    assert hist == [1, 12, 48, 80, 56, 12] and min(forced) > 0
    print('site pairs by size', hist, 'forced right returns', forced)


def merged(g, pairs, y, rows, e, k):
    h = len(pairs)
    out = {}

    def add(v, row):
        assert v not in out and set(row) <= out.keys()
        out[v] = set(row)
        for w in row:
            out[w].add(v)

    def join(v, w):
        assert v != w and w not in out[v]
        out[v].add(w)
        out[w].add(v)

    def right(row):
        return {x + 60 for x in row}

    for x in sorted(e):
        add(x, {z for z in g[x] & e if z < x})
        add(x + 60, right({z for z in g[x] & e if z < x}))
    matches = list(zip(sorted(y), sorted(y, reverse=True)))[:k]
    base = right(y) | (y - {x for x, _ in matches})
    for j, (x, z) in enumerate(matches):
        join(x, z + 60)
        add(120+j, (g[x] & e) | right(g[z] & e))
        base.add(120+j)
    assert len(base) == 24 - 2*h and independent(out, base)

    copies = [tuple(range(140+6*i, 146+6*i)) for i in range(h)]
    data = []
    for i, ((a, b), (r, s)) in enumerate(zip(pairs, rows)):
        A, B = g[a] & e, g[b] & e
        L, D = right(A), right(B)
        R, S = right(r), right(s)
        XR = {x for x, z in matches if z in r}
        XS = {x for x, z in matches if z in s}
        data.append((A, B, L, D, R, S, XR, XS))
        c = copies[i]
        for v, row in zip(c, [A | R, B | S, XS | L, XR | D, A | L, B | D]):
            add(v, row)
        for x, z in LOCAL:
            join(c[x], c[z])
    for c, d in combinations(copies, 2):
        for x, z in CROSS:
            join(c[x], d[z])
    assert len(out) == 120 + 2*h + k
    simple_triangle_free(out)

    # The ten sets of 86, section 1. Expose both edges of copy zero.
    A, B, L, D, R, S, XR, XS = data[0]
    r, s, u, v, w, z = copies[0]
    later = copies[1:]
    U = XS | {c[0] for c in later}
    W = XR | {c[1] for c in later}
    R = R | {c[3] for c in later}
    S = S | {c[2] for c in later}
    parts = [L, D, A, B, {r}, {s}, R, S, U, W]
    anchors = base | {c[j] for c in later for j in (2, 4)}
    ext = exposed(out, [(u, v), (w, z)], anchors, 24)
    assert all(row <= ext for row in parts)
    assert all(x.isdisjoint(y) for x, y in combinations(parts, 2))
    assert out[r] - ext == {u, z} and out[s] - ext == {v, w} and s in out[r]
    assert out[r] & ext == R | A | {s} and out[s] & ext == S | B | {r}
    assert out[u] & ext == L | U | {r} and out[v] & ext == D | W | {s}
    assert out[w] & ext == L | A | {s} and out[z] & ext == D | B | {r}

    # Width h again. Directly check the two-point extension of every trace.
    new_pairs = [(c[2], c[3]) for c in copies]
    anchors = base | {c[4] for c in copies}
    ext = exposed(out, new_pairs, anchors, 24)
    for i, c in enumerate(copies):
        A, B, L, D, R, S, XR, XS = data[i]
        x, z = new_pairs[i]
        free = ext - out[x] - out[z]
        new_rows = [A | R | {c[5]}, B | S | {c[4]}]
        assert new_rows[0].isdisjoint(new_rows[1])
        for t, row in enumerate(new_rows):
            assert row == out[c[t]] & free and independent(out, row)
            test = free - row
            for j, pair in enumerate(new_pairs):
                if i != j:
                    side = t if i < j else 1-t
                    assert pair[1-side] in out[c[t]]
                    assert out[pair[1-side]].isdisjoint(row)
                    test.add(pair[side])
            a, b = c[t], c[3-t]
            assert a != b and b not in out[a]
            assert test.isdisjoint(out[a] | out[b] | {a, b})
    return len(out)


def main(path):
    if not __debug__:
        raise RuntimeError('Run without optimization')
    local_checks()
    g = load(path)
    for h in range(1, 8):
        pairs = EDGES[:h]
        added = EDGES[h:]
        y = ANCHORS | {u for u, _ in added}
        rows = [(r | {v for _, v in added}, s | {u for u, _ in added})
                for r, s in ROWS[:h]]
        e, total, tight = traces(g, pairs, y, rows)
        sizes = [merged(g, pairs, y, rows, e, k) for k in range(len(y)+1)]
        print('h', h, 'exterior sets', total, 'tight', tight,
              'prepared and trace orders', sizes[0], 'through', sizes[-1])


if __name__ == '__main__':
    main(sys.argv[1])
