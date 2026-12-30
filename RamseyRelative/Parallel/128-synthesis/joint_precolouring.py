"""Checks for JointPrecolouring.md, with assertions enabled."""
from collections import Counter
from itertools import product
from boundary_gain import conflicts, points, subsets, rank_function
from forced_shores import edges


def bits(*labels):
    return sum(1 << i for i in labels)


base = {bits(*e) for e in edges}
edge = bits(0, 1)


def neighbours(vertex, graph):
    return sum(e ^ vertex for e in graph if vertex & e)


def projection(bans, h, u, w):
    options = []
    for f in bans:
        if f & (h | u | w) != f:
            continue
        assert f & u and f & w
        options.append(tuple(i | j for i in points(f & u) for j in points(f & w)))
    return options


def matched(w, u, pairs):
    if not w:
        return True
    v = w & -w
    return any(matched(w ^ v, u ^ x, pairs) for x in points(u) if x | v in pairs)


def verify(intrinsic=False):
    v = bits(*range(12))
    t = bits(2, 4, 6, 7, 9, 11)
    bans = conflicts(v, base)
    rank = rank_function(bans)
    c = rank(v)
    assert c == t.bit_count() == 6
    assert not any(f & t == f for f in conflicts(v ^ edge, base))
    nx, ny = (neighbours(x, base) for x in points(edge))
    assert not t & nx & ny
    stats = Counter()
    revised = conflicts(v, base - {edge})
    for s in subsets(v):
        if s.bit_count() != c+1 or any(f & s == f for f in revised):
            continue
        h, u, w = t & s, t & ~s, s & ~(t | edge)
        if intrinsic:
            bans = conflicts(v ^ edge, base)
            rank = rank_function(bans)
            w &= ~(nx & ny)
        gap = u.bit_count()-w.bit_count()
        assert gap >= 2 if intrinsic else gap == 1
        stats["witnesses"] += 1
        small = set()
        for d in reversed(list(subsets(u))):
            if any(d & i == i for i in small):
                continue
            if not any((h | d | k).bit_count() == rank(h | d | k) == c for k in subsets(w)):
                continue
            small.add(d)
            for keep in subsets(w):
                top = h | d | keep
                if top.bit_count() != c or rank(top) != c:
                    continue
                f = w ^ keep
                stats["reduced pairs"] += 1
                g = h | keep
                for z in subsets(d | f):
                    other = g | ((d | f) ^ z)
                    if not intrinsic and rank(g | z) == (g | z).bit_count() and rank(other) == other.bit_count() == c:
                        assert z == f
                for pairs in product(*projection(bans, g, d, f)):
                    assert all(matched(f, d ^ x, pairs) for x in points(d))
                    stats["reduced projections"] += 1
        exposed = set()
        for pairs in product(*projection(bans, h, u, w)):
            assert matched(w, u, pairs)
            tight = set()
            for d in reversed(list(subsets(u))):
                if any(i & d == i for i in tight):
                    continue
                f = 0
                for p in pairs:
                    if p & d:
                        f |= p & w
                if d.bit_count() - f.bit_count() < gap:
                    continue
                tight.add(d)
                top = h | d | (w ^ f)
                assert rank(top) == top.bit_count() == c
                assert d & nx and d & ny
                assert all(matched(f, d ^ x, pairs) for x in points(d))
            assert len(tight) == 1
            exposed.update(tight)
            stats["projections"] += 1
        assert small <= exposed
        if intrinsic:
            assert small == {u}
    print(stats)


def competing():
    # Two abstract projected systems, one for each direction of section 4.
    # They test the set identities only, without claiming graph realizations.
    for g, bans in enumerate(([9, 10, 12, 22], [25, 10, 20])):
        u, w = 7, 24
        rank = rank_function(bans)
        assert rank(u | w) == 3
        tops = [z for z in subsets(u | w) if rank(z) == z.bit_count() == 3]
        pairs = [(z & u, w & ~z) for z in tops
                 if not any((q & u) != (z & u) and not q & u & ~z for q in tops)]
        assert len(pairs) == 2
        (d, f), (e, h) = pairs
        assert (d & e).bit_count() - (f & h).bit_count() == g
        minus, plus = (d & e) | (w & ~(f & h)), (d | e) | (w & ~(f | h))
        assert minus.bit_count() - rank(minus) == g
        assert plus.bit_count() - rank(plus) == 1-g



def path_example(r):
    # Replace point 9 by false twins joined by a path with 2r internal points.
    twin = 1 << 12
    graph = base | {e ^ (1 << 9) ^ twin for e in base if e & (1 << 9)}
    path = [9] + list(range(13, 13+2*r)) + [12]
    graph.update(bits(i, j) for i, j in zip(path, path[1:]))
    v = bits(*range(13+2*r))
    t = bits(2, 4, 6, 7, 11, *path[::2])
    s = bits(0, 1, 4, 6, 8, 11, *path[1::2])
    assert not any(f & t == f for f in conflicts(v ^ edge, graph))
    assert not any(f & s == f for f in conflicts(v, graph - {edge}))
    h, u, w = t & s, t & ~s, s & ~(t | edge)
    options = projection(conflicts(v, graph), h, u, w)
    assert {p[0] for p in options if len(p) == 1} == {bits(i,j) for i,j in zip(path,path[1:])}
    assert sum(len(p) > 1 for p in options) == 4
    if r <= 3:
        assert rank_function(conflicts(v, graph))(v) == 6+r


if __name__ == "__main__":
    verify()
    verify(True)
    competing()
    for r in range(1, 8):
        path_example(r)
