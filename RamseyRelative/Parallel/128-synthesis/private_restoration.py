"""Local checks for PrivateRestoration.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations
from boundary_gain import conflicts, points, subsets, rank_function


def check(n, edges, counts):
    v = (1 << n) - 1
    if any(sum(e & x == e for e in edges) == 6
           for x in map(sum, combinations(points(v), 4))):
        return
    bans = conflicts(v, edges)
    rank = rank_function(bans)
    c = rank(v)
    safe = {x for x in subsets(v) if rank(x) == x.bit_count()}
    excesses = [x for x in subsets(v) if x.bit_count() == c+1]
    for t in safe:
        if t.bit_count() != c:
            continue
        outside = v ^ t
        mixed = rank_function([f for f in bans if f & t])
        minimal = {}
        for p in reversed(list(subsets(outside))):
            if mixed(t | p) > c and not any(q & p == q for q in minimal):
                minimal[p] = [f for f in bans if f & p == f]
                assert minimal[p]
        for a in subsets(t):
            b = t ^ a
            if not a or a >= b:
                continue

            def neighbours(side):
                return sum(x for x in points(outside) if any(e & x and e & side for e in edges))

            na, nb = neighbours(a), neighbours(b)
            q, l, r = na & nb, na & ~nb, nb & ~na
            assert na | nb == outside
            assert rank(a | l) == a.bit_count() and rank(b | r) == b.bit_count()
            counts["splits"] += 1
            if not l or not r:
                continue
            guards = []
            for p, fs in minimal.items():
                if all(f & l and f & r and not f & q for f in fs):
                    assert p & q
                    guards.append(sum(x for x in points(p) if any(f & x for f in fs)))
            for y in subsets(l | r):
                avoidable = all(y & g for g in guards)
                relaxed = rank_function([f for f in bans
                                         if not (f & l and f & r and not f & (q | y))])
                assert avoidable == (relaxed(v) <= c)
                counts["cover tests"] += 1
                counts["forced"] += not avoidable
            erase = {e for e in edges if e & l and e & r and e not in bans}
            counts["marked splits"] += bool(erase)
            revised = conflicts(v, edges - erase)
            escaped = False
            for s in excesses:
                fs = [f for f in bans if f & s == f]
                if not all(f & l and f & r for f in fs):
                    continue
                d, a0, b0 = s & q, s & a, s & b
                assert d and d | a0 | b0 in safe
                ca, cb = (a ^ a0).bit_count() - (l & s).bit_count(), (b ^ b0).bit_count() - (r & s).bit_count()
                assert min(ca, cb) >= 0 and ca + cb == d.bit_count()-1
                for base, budget in ((a | b0, cb), (b | a0, ca)):
                    assert max(z.bit_count() for z in subsets(d) if base | z in safe) <= budget
                counts["restorations"] += 1
                if not any(f & s == f for f in revised):
                    counts["actual escapes"] += 1
                    escaped = True
                    counts["only common tips"] += all(f & q for f in fs)
            counts["repairs"] += bool(erase) and not escaped


if __name__ == "__main__":
    counts = Counter()
    pairs = list(map(sum, combinations(points(31), 2)))
    for mask in range(1 << len(pairs)):
        check(5, {e for i, e in enumerate(pairs) if mask >> i & 1}, counts)
    print(counts)
    from forced_shores import edges
    module = Counter()
    check(12, {sum(1 << i for i in e) for e in edges}, module)
    print(module)
    assert counts["forced"] == 60
    assert module["marked splits"] == 120 and not module["forced"]
    assert module["actual escapes"] == module["only common tips"] == 1680
    star = Counter()
    check(7, {1 | 8, 2 | 16, 4 | 32, 1 | 64, 2 | 64, 4 | 64,
              8 | 16, 8 | 32, 16 | 32}, star)
    assert star["repairs"] == star["marked splits"] == 3
    print(star)
