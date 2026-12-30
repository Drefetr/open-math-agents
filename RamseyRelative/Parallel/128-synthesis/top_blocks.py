"""Finite checks for TopBlocks.md. Use Python with assertions enabled."""
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb
from boundary_gain import points, subsets, conflicts


def independent_number(v, edges):
    return max(s.bit_count() for s in subsets(v) if not any(e & s == e for e in edges))


def check(v, graph, bans, tops, t):
    c = t.bit_count()
    o = v ^ t
    out = list(points(o))
    pairs = list(map(sum, combinations(out, 2)))
    forced, tips, residual = {}, {}, {}
    for w in out:
        forced[w] = 0
        for f in bans:
            if f & o == w:
                forced[w] |= f & t
        assert forced[w]
        if forced[w].bit_count() == 1:
            assert t ^ forced[w] ^ w in tops
            assert all(t ^ forced[w] ^ u not in tops for u in out if u != w)
    for e in pairs:
        tips[e] = sum(i for i in points(t) if i | e in bans)
        residual[e] = tips[e]
        for x in points(e):
            residual[e] &= ~forced[x]
            if e in graph:
                assert any(x | i not in graph for i in points(forced[e ^ x]))
    singles = sum(w for w in out if forced[w].bit_count() == 1)
    limit = independent_number(singles, [e for e in pairs if tips[e]])
    opt = {b: 0 for b in subsets(t)}
    max_one = 0
    assignments = 0
    for labels in product(*[list(subsets(t ^ forced[w])) for w in out]):
        a = {w: forced[w] | label for w, label in zip(out, labels)}
        if any(tips[x | y] & ~(a[x] | a[y]) for x, y in combinations(out, 2)):
            continue
        assignments += 1
        max_one = max(max_one, sum(m.bit_count() == 1 for m in a.values()))
        for other in tops:
            for sub in subsets(other & o):
                owners = 0
                for x in points(sub):
                    owners |= a[x]
                assert (owners & ~other).bit_count() >= sub.bit_count()
        for b in subsets(t):
            left = sum(w for w in out if not a[w] & ~b)
            opt[b] = max(opt[b], left.bit_count())
            assert all(not (f & (t ^ b) and not f & ~(t | left)) for f in bans)
    assert max_one == limit
    for b in opt:
        available = sum(w for w in out if not forced[w] & ~b)
        assert opt[b] == independent_number(available, [e for e in pairs if tips[e] & ~b])
    for size in range(1, c):
        def p(j):
            return Fraction(comb(size, j), comb(c, j)) if j <= size else Fraction(0)
        def weight(labels):
            return p(labels.bit_count())
        lower = upper = active = conditional = coarse = 0
        for w in out:
            f = forced[w]
            prob = weight(f)
            if prob:
                load = sum(1-weight(f | residual[w | z])/prob for z in out if z != w)
                lower += prob/(1+load)
            s = sum(w | i in graph for i in points(t))
            bound = sum(w | z in graph for z in out if z != w)*(p(f.bit_count()+1)-p(s+1))
            upper += bound
            if prob:
                hw = sum(weight(f | forced[z])-weight(f | forced[z] | tips[w | z])
                         for z in out if z != w)
                assert hw <= bound and hw <= prob*load
                conditional += prob**2/(prob+hw)
                coarse += prob**2/(prob+bound)
        for x, y in combinations(out, 2):
            f = forced[x] | forced[y]
            active += weight(f)-weight(f | tips[x | y])
        assert 2*active <= upper
        best = 0
        for order in permutations(out):
            a = forced.copy()
            for x, y in combinations(order, 2):
                a[y] |= residual[x | y]
            best = max(best, sum(weight(u) for u in a.values()))
        ceiling = len(out)*p(2)+limit*(p(1)-p(2))
        ceiling -= sum(p(2)-weight(u) for u in forced.values() if u.bit_count() > 2)
        assert lower <= best <= ceiling
        adaptive = Fraction(sum(opt[b] for b in opt if b.bit_count() == size), comb(c, size))
        assert best <= adaptive and max(lower, coarse) <= conditional <= adaptive
    return assignments


if __name__ == "__main__":
    v = 31
    es = list(map(sum, combinations(points(v), 2)))
    total = num = 0
    for mask in subsets((1 << len(es))-1):
        g = {e for j, e in enumerate(es) if mask >> j & 1}
        if any(sum(e & u == e for e in g) == 6 for u in (v ^ x for x in points(v))):
            continue
        bans = conflicts(v, g)
        safe = [u for u in subsets(v) if not any(f & u == f for f in bans)]
        c = max(map(int.bit_count, safe))
        tops = {u for u in safe if u.bit_count() == c}
        for t in tops:
            total += check(v, g, bans, tops, t)
            num += 1
    print(num, "maximum sets,", total, "legal block systems")
    for h in range(1, 50):
        c = 3*h
        b = c//2
        p1, p2, p3 = [Fraction(comb(b, j), comb(c, j)) for j in range(1, 4)]
        assert p1-2*p2+p3 == Fraction(comb(c-3, b-1), comb(c, b))
    print("fixed/adaptive gap identity passed")
