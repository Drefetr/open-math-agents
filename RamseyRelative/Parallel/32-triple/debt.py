"""Replay the r=2,t=1 control on the finite pre-sender version of 19's seed.
Supply the pinned directory of 20-batch as the only argument.
"""
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys


def replay():
    path = Path(sys.argv[1]).resolve()
    for filename, digest in (
        ("check.py", "1a134fb4389ad840e8546fdf64279d244bb3da79"),
        ("cover.py", "fd557200566173cff4a34501b92261637309c8cc"),
    ):
        raw = (path/filename).read_bytes()
        header = b"blob %d\0" % len(raw)
        assert sha1(header+raw).hexdigest() == digest
    sys.path.insert(0, str(path))
    from check import build, rank_function

    bits = range(2)
    sides, cores, shared, neutrals = build(2)
    old = set(sides[0])
    # Adjacency masks for the enlarged ambient graph. The two signs of
    # each link edge in 19 are fixed here only as a choice of signing.
    vertices = {v: i for i, v in enumerate(sorted(old, key=repr))}
    adj = [0]*len(vertices)
    marked = {}

    def index(v):
        if v not in vertices:
            vertices[v] = len(adj)
            adj.append(0)
        return vertices[v]

    def join(a, b, sign=None):
        x, y = sorted([index(a), index(b)])
        assert x != y and not adj[x] >> y & 1
        adj[x] |= 1 << y
        adj[y] |= 1 << x
        if sign is not None:
            marked[x, y] = sign

    for x in old:
        for y in sides[0][x] | sides[1][x]:
            if index(x) < index(y):
                colour = None if y in sides[0][x] & sides[1][x] else int(y in sides[1][x])
                join(x, y, colour)

    roots = [("a", j) for j in range(3)]
    extra = set(roots)
    for j, a in enumerate(roots):
        def vertex(x):
            v = ("link", j, x)
            extra.add(v)
            return v

        for x in range(9):
            join(a, vertex(x), 2)  # marked but erased before signing
        for i in bits:
            cycle = [0] + list(range(4*i+1, 4*i+5))
            for r, x in enumerate(cycle):
                y = cycle[(r+1) % 5]
                sign = (r+i) % 2
                join(vertex(x), vertex(y), sign)
                z = ("z19", j, i, r)
                extra.add(z)
                for end in (x, y):
                    q = ("q19", j, i, r, end)
                    extra.add(q)
                    join(vertex(end), z, 1-sign)
                    join(q, vertex(end), sign)
                    join(q, z, sign)
    assert len(extra) == 3*40
    common = {("common", i) for i in range(400)}
    extra |= common
    for a, v in product(roots, common):
        join(a, v)
    markers = {("e", i, b) for i, b in product(bits, repeat=2)}
    free = {("n", i, 0) for i in bits}
    for v in markers | free | {"f"}:
        join(roots[0], v)

    for i, v in product(bits, extra):
        p = ("n", i, v)
        neutrals[i].add(p)
        if v != roots[0]:
            join(p, v)
        for r in bits:
            join(p, (i, r, 0))
    for p, q in product(*neutrals):
        if (p not in old or q not in old) and p[2] != q[2]:
            join(p, q)

    def points(s):
        while s:
            low = s & -s
            yield low.bit_length()-1
            s -= low

    def mask(vs):
        return sum(1 << vertices[v] for v in vs)

    def check_independent(g, vs):
        word = mask(vs)
        assert not any(g[i] & word for i in points(word))

    for x, neighbours in enumerate(adj):
        for y in points(neighbours >> (x+1) << (x+1)):
            common_xy = neighbours & adj[y]
            assert bool(common_xy) == ((x, y) in marked)
            assert all(not adj[p] & common_xy for p in points(common_xy))
    s = len(extra) + len(shared)
    c = 150+s
    cap = c+2
    assert len(neutrals[0]) == len(neutrals[1]) == c-64
    bare = [common | markers | free | {"f"}] + [
        common | {("n", i, a) for i in bits} for a in roots[1:]]
    for a, row in zip(roots, bare):
        assert set(points(adj[index(a)])) - mask_indices(a, marked, vertices) == set(points(mask(row)))
        check_independent(adj, row)
    print("Debt pre-sender n N C", len(adj), len(adj)-3, cap, "bare rows", *map(len, bare))
    for sign, side in enumerate(sides):
        h = adj.copy()
        for (x, y), colour in marked.items():
            if colour != sign:
                h[x] ^= 1 << y
                h[y] ^= 1 << x
        assert all(not h[x] & h[y] for x, row in enumerate(h) for y in points(row))
        # Signed core rank including any selected opposite vertices is <=32.
        rank = rank_function(side)
        for i, r in product(bits, repeat=2):
            links = {(1-i, r, b) for b in bits}
            assert rank(cores[i, r] | links) == 32
            assert all(index(("n", i, (r, b))) in points(h[index((i, r, b))]) for b in bits)
            for x in cores[1-i, r] | shared | extra:
                if x != roots[0]:
                    assert h[index(x)] >> index(("n", i, x)) & 1
        planted = neutrals[1] | {x for i in bits for x in cores[1, i]
                                  if x[0] == "g" or x[3] == sign}
        check_independent(h, planted | {("o", i) for i in bits})
        assert len(planted) == c
        # Verify actual projected row intersections for the six-site lower witness.
        def neighbours(x):
            return {v for v in vertices if h[index(x)] >> index(v) & 1}

        boundary = {(i, j, b) for i, j, b in product(bits, repeat=3)}
        boundary |= {(letter, i) for letter in "op" for i in bits}
        anchors = [neighbours((0, 0, b))-boundary for b in bits]
        link = [r & cores[1, 0] for r in anchors]
        charged = (link[0] | link[1]) & planted
        assert len(charged) == 2
        trace = planted - charged - {("n", 1, 0)}
        extra_rows = [link[b] | {("g", 0, 0, 1, 2, b), "f"} | free | markers for b in bits]
        chosen = anchors + extra_rows + [{"f", ("e", 0, 0), ("e", 0, 1)}, bare[0]]
        for r in chosen:
            check_independent(h, r)
            assert not trace & r
        assert all(a & b for a in chosen[:4] for b in chosen[4:])
        assert chosen[4] & chosen[5] and len(trace)+len(chosen) == cap+1
        # Every subset of bare restorations has distinct missing labels
        # on either represented class, and the both/neither estimate holds.
        for i, pattern in product(bits, range(8)):
            charges = set()
            for j in points(pattern):
                label = 0 if not j else roots[j]
                pay = ("n", i, label)
                assert pay in bare[j] and pay not in charges
                charges.add(pay)
            assert len(charges) == pattern.bit_count()
        assert c-8+6+3 <= cap
        print("sign", sign, "prescribed lower witness", len(trace)+len(chosen),
              "unchanged side +3", cap, "class/subset checks", 16)


def mask_indices(a, marked, vertices):
    i = vertices[a]
    return {x+y-i for x, y in marked if i in (x, y)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
