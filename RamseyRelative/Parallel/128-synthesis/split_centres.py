"""Finite regressions for SplitCentres. Standard library only."""
from itertools import product
from record_splits import conflicts, e, rank, safe, subsets


def split(t, s, h, a):
    # Return a path or actually colour the components, splitting one star.
    nb = {x: {y for y in t | s if x != y and e(x, y) in h}
          for x in t | s}
    mixed = {x for x in s if nb[x] & a and nb[x] & (t-a)}
    for x in mixed:
        for y in nb[x]:
            if nb[y] - {x}:
                z = next(iter(nb[x] & (t-a if y in a else a)))
                return (z, x, y, next(iter(nb[y]-{x})))
    leaves = set().union(*(nb[x] for x in mixed))
    u, v = set(a-leaves), set(t-a-leaves)
    for x in s-mixed:
        (v if nb[x] & a else u).add(x)
    for x in sorted(mixed):
        k = min(len(a)-len(u & t), len(nb[x]))
        l = sorted(nb[x])
        u.update(l[:k])
        v.update(l[k:])
        if not k:
            u.add(x)
        elif k == len(l):
            v.add(x)
    return u, v


def verify(t, s, h, a, f):
    ans = split(t, s, h, a)
    if len(ans) == 4:
        assert len(set(ans)) == 4
        assert all(e(x, y) in h for x, y in zip(ans, ans[1:]))
        assert len({ans[0], ans[2]} & a) == 1
        return 0
    u, v = ans
    assert not u & v and len(u & t) == len(a) and len(v & t) == len(t-a)
    assert len(u | v) >= len(t | s)-1 and safe(u, f) and safe(v, f)
    return 1 + int(len(u | v) < len(t | s))


def small():
    t, s = set(range(4)), set(range(4, 7))
    counts = [0]*3
    for h in subsets({e(i, j) for i in t for j in s}):
        for a in subsets(t):
            counts[verify(t, s, h, a, h)] += 1
    assert all(counts)
    print("path, intact, one discarded", counts)
    # Two triangles sharing a point, plus a bare edge.
    t, s = {0, 1, 2}, {3, 4, 5}
    g = {e(0, 1), e(0, 3), e(1, 3), e(1, 4), e(1, 5), e(4, 5), e(2, 3)}
    f = conflicts(t | s, g)
    assert sorted(map(len, f)) == [2, 3, 3]
    total = 0
    for d in subsets(t | s):
        q = [c for c in f if not c & d]
        options = [[e(x, y) for x in c & t for y in c & s] for c in q]
        for p in product(*options):
            for a in subsets(t-d):
                verify(t-d, s-d, set(p), a, f)
                total += 1
    print("frozen triangle cases", total)


def matching(t, h):
    mate = {}

    def visit(x, seen):
        for edge in h:
            if x not in edge:
                continue
            y, = edge-{x}
            if y in seen:
                continue
            seen.add(y)
            if y not in mate or visit(mate[y], seen):
                mate[y] = x
                return True
        return False
    return sum(visit(x, set()) for x in t)


def exact():
    # Enumerate all ways to leave part of a two-shore graph outside.
    t, s = {0, 1, 2}, {3, 4, 5}
    g = {e(0, 1), e(0, 3), e(1, 3), e(1, 4), e(1, 5), e(4, 5), e(2, 3)}
    f = conflicts(t | s, g)
    total = 0
    for w in subsets(t | s):
        for r in subsets(w):
            if not safe(r, f):
                continue
            live = {x for x in (t | s)-w if safe(r | {x}, f)}
            best = 0
            for v in subsets(live):
                if not safe(r | (v & t), f) or not safe(r | (v & s), f):
                    continue
                options = [[e(x, y) for x in c & t & v for y in c & s & v]
                           for c in f if c <= v | r]
                for p in product(*options):
                    best = max(best, len(v)-matching(t & v, p))
            assert best == max(len(q) for q in subsets(live) if safe(r | q, f))
            total += 1
    print("optimized returns", total)


def ring(m):
    t = {6*i+j for i in range(m) for j in (0, 2)}
    s = {x+1 for x in t}
    w = set(range(6*m))-t-s
    g, out = set(), set()
    sites = []
    for i in range(m):
        a = 6*i
        g.update(e(a+j, a+j+1) for j in range(3))
        g.update([e(a, a+4), e(a+3, a+5)])
        p = [6*m+5*((i+1) % m)+j for j in range(5)]
        sites.append(set(p))
        out.update(e(p[j-1], p[j]) for j in range(5))
        out.update(e(p[j], a+4+j%2) for j in range(3))
    assert conflicts(t | s | w, g) == g
    new = w.union(*sites)
    assert conflicts(new, out) == out
    for r in subsets(w):
        live = {x for x in t | s if safe(r | {x}, g)}
        h = {edge for edge in g if edge <= live}
        returns = len(live)-matching(t & live, h)
        pays = [rank({x for x in p if safe(r | {x}, out)}, out)
                for p in sites]
        assert returns == sum(pays) == 2*m-sum(
            {6*i+4, 6*i+5} <= r for i in range(m))
        if r == {4, 5}:
            assert pays[-1] == 2 and rank(live & set(range(4)), h) == 1
    if m <= 3:
        assert rank(t | s | w, g) == rank(new, out) == 3*m
    print("ring", m, "exteriors", 4**m, "gain", len(new)-6*m)


if __name__ == "__main__":
    small()
    exact()
    for size in range(2, 6):
        ring(size)
