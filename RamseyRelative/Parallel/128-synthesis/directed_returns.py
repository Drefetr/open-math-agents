"""Finite checks for DirectedReturns.md. No external libraries."""
from itertools import combinations, product
from random import Random
from boundary_gain import conflicts, points, subsets
from joint_precolouring import base, bits, edge, neighbours, projection


def pack(masks):
    counts = {0: 0}
    for mask in masks:
        for old, count in list(counts.items()):
            if not old & mask:
                counts[old | mask] = max(counts.get(old | mask, 0), count + 1)
    return max(counts.values())


def paths(n, clauses):
    # Enumerate simple paths directly, including a lone doubly forced point.
    starts = ends = 0
    out = {p: 0 for p in points((1 << n)-1)}
    for scope, bad, _ in clauses:
        if scope.bit_count() == 1:
            if bad:
                ends |= scope
            else:
                starts |= scope
        else:
            assert 0 < bad < scope
            out[bad] |= scope ^ bad
    seen = set()

    def walk(x, used):
        if x & ends:
            seen.add(used)
            return
        for y in points(out[x] & ~used):
            walk(y, used | y)

    for x in points(starts):
        walk(x, x)
    return pack(seen)


def direct(n, clauses):
    best = n
    for values in product((-1, 0, 1), repeat=n):
        kept = sum(1 << i for i, x in enumerate(values) if x >= 0)
        ones = sum(1 << i for i, x in enumerate(values) if x == 1)
        if all(kept & v != v or ones & v != bad for v, bad, _ in clauses):
            best = min(best, n-kept.bit_count())
    return best


def verify():
    rng = Random(151)
    states = orientations = 0
    for n in range(1, 6):
        v = (1 << n)-1
        for _ in range(50):
            clauses = []
            for i in points(v):
                for a in (0, i):
                    if rng.randrange(3) == 0:
                        clauses.append((i, a, rng.choice((1, 2, 4, 3, 5, 6))))
            for i, j in combinations(points(v), 2):
                for bad in (i, j, 0, i | j):
                    if rng.randrange(4) == 0:
                        clauses.append((i | j, bad, rng.choice((1, 2, 4) if bad in (0, i | j)
                                                            else (0, 1, 2, 4))))
            mixed = mono_cost = 100
            for lost in subsets(7):
                surviving = [c for c in clauses if not c[2] & lost]
                mono = [c for c in surviving if c[0].bit_count() == 1 or 0 < c[1] < c[0]]
                same = [c for c in surviving if c not in mono]
                initial = paths(n, mono)
                assert initial == direct(n, mono)
                actual = direct(n, surviving)
                states += 1
                best = cover = 100
                for choices in product(*(list(points(scope)) for scope, _, _ in same)):
                    pinned = mono + [(x, x & bad, tip) for x, (_, bad, tip) in zip(choices, same)]
                    best = min(best, paths(n, pinned))
                    cover = min(cover, pack([x | (t << n) for x, (_, _, t) in zip(choices, same)]))
                    orientations += 1
                assert actual == best
                tau = min(z.bit_count() for z in subsets(v | (7 << n))
                          if all(z & (scope | (tip << n)) for scope, _, tip in same))
                assert cover == tau
                mixed = min(mixed, lost.bit_count()+actual)
                mono_cost = min(mono_cost, lost.bit_count()+initial)
                if not lost:
                    full_cover = tau
            assert mixed <= mono_cost + full_cover
    print(states, "surviving formulas,", orientations, "pinnings")


def cycle(h):
    # Odd cycle with private tips, h = independence number.
    n = 2*h+1
    g = set(base)
    s, t = 2899, 2772
    w = contacts = 0
    vs = [12+6*i for i in range(n)]
    common = bits(*range(12+6*n, 12+7*n+h))
    t |= common
    s |= common
    for i, x in enumerate(vs):
        y = vs[(i+1) % n]
        u, a, d, r, z = range(x+1, x+6)
        g.update(bits(j, k) for j, k in ((x,y), (x,r), (y,r), (u,z), (x,u),
                                         (7,a), (a,d), (d,x)))
        s |= bits(a, x)
        t |= bits(d, u)
        w |= bits(x, u)
        contacts |= bits(r, z)
    g.update(i | j for i in points(contacts) for j in points(common))
    v = bits(*range(12+7*n+h))
    assert not any(f & t == f for f in conflicts(v ^ edge, g))
    assert not any(f & s == f for f in conflicts(v, g - {edge}))
    assert not t & neighbours(1, g) & neighbours(2, g)
    bans = set(conflicts(v, g))
    opts = projection(bans, s & t, t & ~s, s & ~(t | edge | bits(8)))
    assert all(all(p & w != p or p in bans for p in options) for options in opts)
    rset = contacts | (s & 4095 & ~1) | bits(*(x+2 for x in vs))
    assert not any(f & rset == f for f in conflicts(v ^ w, g))
    assert t.bit_count()-rset.bit_count() == h
    assert {f for f in bans if f & w and f & rset and f & (w | rset) == f} == (
        {bits(x, vs[(i+1) % n], x+4) for i, x in enumerate(vs)}
        | {bits(x+1, x+5) for x in vs})
    units = [(bits(i), 0, 0) for i in range(n)]
    same = [(bits(i, (i+1) % n),)*2 + (0,) for i in range(n)]
    assert paths(n, units) == 0 and direct(n, units + same) == h+1
    assert pack([p for p, _, _ in same]) == h
    assert min(paths(n, units + [(i, i, 0) for i in ends])
               for ends in product(*(list(points(p)) for p, _, _ in same))) == h+1
    print("Cycle", n, "order", v.bit_count())


if __name__ == "__main__":
    verify()
    cycle(2)
    cycle(3)
