"""Regressions for TerminalCovers, standard library only."""
from itertools import combinations
from math import comb
from random import Random
from target_rows import triangles, run, moves
from record_splits import conflicts, subsets, safe, pairs, e

rng = Random(717)


def terminal(t, pins, deferred):
    # Hold all pins even where a triangle is ordinary.
    while True:
        choices = [m for m in moves(t, deferred) if not m & pins]
        if not choices:
            return t
        m = rng.choice(choices)
        t = {w for w in t if not any(a <= w for a in m)}


def targets(edges, j):
    return {a for a in edges if any(all(x != y and e(x, y) in edges
                                        for y in a) for x in j)}


def cover(f):
    v = set().union(*f)
    return next(z for z in subsets(v) if all(a & z for a in f))


def block():
    v = set(range(17))
    edges = {e(i, (i+j) % 17) for i in v for j in (1, 2, 4, 8)}
    t = triangles(v, edges)
    assert len(t) == 68
    for a in edges:
        assert sum(a <= z for z in t) == 3
    assert not next(moves(t, {e(0, 1)}), None)
    return edges


def glue(edges):
    for n in (2, 5, 7):
        f = {e(i, (i+1) % n) for i in range(n)}
        v = set(range(n))
        g = set()
        for k, (a, b) in enumerate(f):
            mapping = [a, b]+[(k, i) for i in range(2, 17)]
            v.update(mapping)
            g.update(e(mapping[i], mapping[j]) for i, j in edges)
        t = triangles(v, g)
        assert len(t) == 68*len(f)
        # Check the embedded stable subfamilies separately. A successful
        # first loss on the union would restrict to a success on one.
        for k, a in enumerate(f):
            local = a | {(k, i) for i in range(2, 17)}
            part = {w for w in t if w <= local}
            assert len(part) == 68 and f & set(pairs(local)) == {a}
            assert not next(moves(part, {a}), None)
        assert len(cover(f)) == (n+1)//2
        z = cover(f)
        assert not any(a <= w for a in f for w in triangles(v-z, g))


def packet():
    j = set(range(4))
    for i in j:
        u, z, w, v = range(4, 8)
        path = {u, z, w, v}
        g = {e(u, z), e(z, w), e(w, v), e(i, w), e(i, v)}
        g.update(e(x, y) for x in j-{i} for y in (u, z))
        bad = conflicts(j | path, g)
        assert {a for a in bad if len(a) == 2} == {e(z, w)}
        for a in subsets(j):
            best = max(len(s) for s in subsets(path) if safe(s | a, bad))
            assert best == 3-int(i in a and len(a) > 1)
            f = targets(g, a)
            left = terminal(triangles((j | path)-a, g), targets(g, j), f)
            assert not any(b <= w for b in f for w in left)


def coupled():
    count = 0
    live = 0
    for _ in range(350):
        v = set(range(10))
        j = {0, 1, 2}
        g = set()
        pool = [a for a in pairs(v) if not a <= j]
        rng.shuffle(pool)
        for a in pool:
            if rng.random() < .37:
                continue
            common = {x for x in v-a if all(e(x, y) in g for y in a)}
            if not any(w <= common for w in g):
                g.add(a)
        bad = conflicts(v, g)
        pins = targets(g, j)
        rows = {}
        for x in j:
            d = set().union(*(a-{x} for a in bad if len(a) == 2 and x in a))
            f = targets(g, {x})
            left = terminal(triangles(v-d-{x}, g), pins, f)
            active = {a for a in f if any(a <= w for w in left)}
            live += bool(active)
            rows[x] = d | cover(active)
            assert not rows[x] & j
            assert not any(a <= w for a in f for w in
                           terminal(triangles(v-d-{x}, g), pins, f)
                           if not w & rows[x])
        for s in range(1, len(j)+1):
            total = 0
            for a in combinations(j, s):
                z = set().union(*(rows[x] for x in a))
                total += len(z)
                h = v-z-set(a)
                f = {b for b in targets(g, a) if b <= h}
                left, out = run(h, {b for b in g if b <= h}, f)
                assert not any(b <= w for b in f for w in left)
                final = conflicts(h, out)
                assert all(safe(u | set(a), bad) for u in subsets(h)
                           if safe(u, final))
                count += 1
            assert total == sum(comb(len(j), s)-comb(
                len(j)-sum(x in r for r in rows.values()), s) for x in v)
    print("joint openings, nonempty modified singleton graphs:", count, live)


if __name__ == "__main__":
    glue(block())
    packet()
    coupled()
    print("stable blocks, covers, deficits and projections passed")
