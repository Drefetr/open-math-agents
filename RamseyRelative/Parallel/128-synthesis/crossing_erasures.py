"""Finite checks for CrossingErasures.md. Run with assertions enabled."""
from itertools import combinations
from collections import Counter
from boundary_gain import conflicts, points, subsets, rank_function


def components(v, links):
    while v:
        part = v & -v
        while True:
            old = part
            for edge in links:
                if edge & part:
                    part |= edge
            if old == part:
                break
        yield part
        v ^= part


def check(n, edges, stats, only=None):
    v = (1 << n)-1
    if any(sum(e & t == e for e in edges) == 6 for t in map(sum, combinations(points(v), 4))):
        return
    bans = conflicts(v, edges)
    rank = rank_function(bans)
    c = rank(v)
    safe = {t for t in subsets(v) if rank(t) == t.bit_count()}
    def available(x, t):
        return sum(p for p in points(x) if t | p in safe)
    def neighbours(x):
        return sum(p for p in points(v) if any(p | q in edges for q in points(x)))
    for edge in edges - set(bans):
        if only and edge != only:
            continue
        revised = conflicts(v, edges - {edge})
        for s in subsets(v):
            if s.bit_count() != c+1 or any(f & s == f for f in revised):
                continue
            stats["erasures"] += 1
            assert edge & s == edge
            a, b = points(edge)
            tips = neighbours(a) & neighbours(b) & s
            if tips.bit_count() > 1:
                stats["multiple tips"] += 1
            for x in subsets(v):
                if not edge & x or any(f & x == f for f in edges):
                    continue
                t = s & ~x
                assert available(x, t) == s & x & ~edge
                assert available(x, t & ~edge) == s & x
                stats["pool projections"] += 1
            cuts = []
            for left in subsets(s):
                if not left & a or left & b:
                    continue
                right = s ^ left
                assert left in safe and right in safe
                cuts.append((left, right, neighbours(left) & neighbours(right) & ~s))
            for t in safe:
                if t & edge:
                    continue
                d = c-t.bit_count()
                p, q = s & ~t, t & ~s
                links = {i | j for i in points(p) for j in points(q)
                         if any(f & (s | t) == f and f & i and f & j for f in bans)}
                for k in components(p | q, links):
                    assert (k & p).bit_count() - (k & q).bit_count() >= bool(k & edge)
                stats["component comparisons"] += 1
                if d == 0:
                    stats["top comparisons"] += 1
                for left, right, frontier in cuts:
                    if t & frontier:
                        continue
                    assert d > 0
                    for side in (left, right):
                        add = side & ~t
                        rm = neighbours(add) & q
                        assert (t & ~rm) | add in safe
                        assert add.bit_count() > rm.bit_count()
                    stats["missed cuts"] += 1


def run():
    stats = Counter()
    pairs = list(map(sum, combinations(points(31), 2)))
    for mask in range(1 << len(pairs)):
        check(5, {e for i, e in enumerate(pairs) if mask >> i & 1}, stats)
    # One fixed edge in the icosahedral module and in all six-point graphs.
    from forced_shores import edges as module
    check(12, {sum(1 << i for i in e) for e in module}, stats, 3)
    pairs = list(map(sum, combinations(points(63), 2)))
    pairs.remove(3)
    for mask in range(1 << len(pairs)):
        check(6, {3} | {e for i, e in enumerate(pairs) if mask >> i & 1}, stats, 3)
    # Two ends, two secondary tips, one point excluding both secondary
    # tips, and arbitrarily many common neighbours of the original ends.
    for size in range(2, 6):
        edges = {1 | 2, 1 | 4, 2 | 8, 16 | 4, 16 | 8}
        edges.update((1 << i) | endpoint for i in range(5, 5+size)
                     for endpoint in (1, 2, 4, 8))
        check(5+size, edges, stats)
    assert stats['multiple tips'] and stats['top comparisons']
    print(stats)


if __name__ == "__main__":
    run()
