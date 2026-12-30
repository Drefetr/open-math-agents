"""Local checks for SupportRectangles.md. Assertions must be enabled."""
from collections import Counter
from itertools import product
from boundary_gain import conflicts, points, subsets, rank_function
from joint_precolouring import base, bits, edge, matched, neighbours, projection


def verify():
    v = bits(*range(12))
    t = bits(2, 4, 6, 7, 9, 11)
    bans = conflicts(v, base)
    revised = conflicts(v, base - {edge})
    stats = Counter()
    for s in subsets(v):
        if s.bit_count() != 7 or any(f & s == f for f in revised):
            continue
        h, u, w = t & s, t & ~s, s & ~(t | edge)
        tips = w & neighbours(1, base) & neighbours(2, base)
        # Keep every ambient choice on the non-tip columns. Extend
        # constraints meeting a tip to a tip, and those meeting an
        # endpoint to the endpoint, so old edges never change.
        for pairs in product(*projection(bans, h, u, w & ~tips)):
            combined = set(pairs)
            for f in bans:
                if f & (s | t) != f or not f & u or not f & (edge | tips):
                    continue
                z = f & edge or f & tips
                combined.add((z & -z) | (f & u & -(f & u)))
            assert matched((w ^ tips) | edge, u, combined)
            assert all(matched(w | x, u, combined) for x in points(edge))
            assert any(matched((w ^ i) | edge, u, combined) for i in points(tips))
            stats["common projections"] += 1
    print(stats)


def family(m):
    t, s, tri = 2772, 2899, 259
    graph = set(base)
    old = bits(*range(12))
    v = old
    sides = []
    for j, links in enumerate((((0, 7), (8, 2)), ((1, 2), (8, 7)))):
        start = 12 + 2*j*m
        p = bits(*range(start, start+m))
        q = p << m
        sides.append((p, q))
        graph.update(i | z for i in points(p) for z in points(q))
        for i, pair in enumerate(links):
            graph.update(bits(start+i, z) for z in pair)
        graph.add(bits(start+2, 5))
        t |= q
        s |= p
        v |= p | q
    c = 6+2*m
    assert t.bit_count() == c and s.bit_count() == c+1
    assert not t & neighbours(1, graph) & neighbours(2, graph)
    assert not any(f & s == f for f in conflicts(v, graph - {edge}))
    assert [f for f in conflicts(v, graph) if f & s == f] == [tri]
    original = set(conflicts(v, graph))
    assert all(z in original for p, q in sides for z in
               (a | b for a in points(p) for b in points(q)))
    # Saturation forces an old top and a whole shore in each module.
    old_bans = conflicts(old, base)
    assert rank_function(old_bans)(old) == 6
    old_tops = [z for z in subsets(old ^ tri) if z.bit_count() == 6
                and not any(f & z == f for f in old_bans)]
    assert set(old_tops) == {3684, 2792, 2788, 2772}
    tops = [z | a | b for z in old_tops for a, b in product(*sides)]
    gains = {}
    for d in (0, 1, 2, 3, 257, 258):
        bans = conflicts(v ^ d, graph)
        valid = [z for z in tops if not any(f & z == f for f in bans)]
        assert t in valid
        gains[d] = max((z & s).bit_count() for z in valid) - (t & s).bit_count()
    # Each P column is matched to the corresponding Q point. Start
    # alternating searches from old free points 2 and 7.
    columns = sides[0][0] | sides[1][0]
    roots = bits(2, 7)
    u = roots | sides[0][1] | sides[1][1]
    ambient = set(next(product(*projection(original, s & t, u, columns))))
    for d in (0, 1, 2, 3):
        revised = set(conflicts(v ^ d, graph))
        extra = {f for f in revised - original if f & u and f & columns}
        assert len(extra) == d.bit_count()
        reached = roots
        while True:
            old_reached = reached
            for pair in ambient | extra:
                if pair & reached:
                    reached |= (pair & columns) << m
            if reached == old_reached:
                break
        tight = columns & ~(reached >> m)
        assert tight.bit_count() == gains[d]
        switch = (t & ~(tight << m)) | tight
        assert not any(f & switch == f for f in revised)
    assert gains == {0: 2*m, 1: m, 2: m, 3: 0, 257: 0, 258: 0}
    print(m, gains)


if __name__ == "__main__":
    verify()
    for size in (3, 4, 6):
        family(size)
