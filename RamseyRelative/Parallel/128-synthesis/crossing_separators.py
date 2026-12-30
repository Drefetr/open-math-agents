"""Checks for CrossingSeparators.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations
from boundary_gain import conflicts, points, subsets, rank_function
from crossing_erasures import components


def path_check(v, t, k, keep, stats):
    # Use one deterministic full-conflict projection. Directly optimize
    # separator plus bipartite matching and compare with packed paths.
    outside = v ^ t
    j = {i | h for fs in keep.values() for i, h in combinations(points(fs[0]), 2)}

    def packing(family):
        if not family:
            return 0
        item = family[0]
        return max(packing(family[1:]), 1 + packing([e for e in family if not e & item]))

    for survivors in subsets(t):
        for a in subsets(survivors):
            b = survivors ^ a
            if not a or a >= b:
                continue
            def neighbours(side):
                return sum(i for i in points(outside) if any(e & i and e & side for e in k))
            na, nb = neighbours(a), neighbours(b)
            common = na & nb
            neutral = outside & ~(na | nb)
            paths = set()

            def explore(end, used):
                for i in points((neutral | (nb & ~common)) & ~used):
                    if i | end not in j:
                        continue
                    if i & nb:
                        paths.add(used | i)
                    else:
                        explore(i, used | i)

            for start in points(na & ~common):
                explore(start, start)
            best = outside.bit_count()
            for removed in subsets(outside):
                for left in subsets(outside ^ removed):
                    right = outside ^ removed ^ left
                    if left & nb or right & na:
                        continue
                    cost = removed.bit_count() + packing([e for e in j if e & left and e & right])
                    best = min(best, cost)
            assert best == common.bit_count() + packing(list(paths))
            stats["path comparisons"] += 1
            stats["neutral paths"] += any(p & neutral for p in paths)



def check(n, edges, stats):
    v = (1 << n) - 1
    if any(sum(e & x == e for e in edges) == 6
           for x in map(sum, combinations(points(v), 4))):
        return
    bans = conflicts(v, edges)
    rank = rank_function(bans)
    c = rank(v)
    for t in subsets(v):
        if t.bit_count() < 2 or rank(t) < t.bit_count():
            continue
        k = [e for e in edges if (e & t).bit_count() == 1]
        mixed = rank_function([f for f in bans if f & t])
        keep = {}
        for p in reversed(list(subsets(v ^ t))):
            if any(p & q == q for q in keep) or mixed(t | p) <= c:
                continue
            assert mixed(t | p) == c + 1
            keep[p] = [f for f in bans if f & p == f]
            assert keep[p]
            stats["minimal"] += 1
        path_check(v, t, k, keep, stats)
        # Split the graph after deleting the entire joint separator.
        connected = len(list(components(v, k))) == 1
        for z in subsets(v):
            parts = list(components(v ^ z, [e for e in k if not e & z]))
            if len(parts) < 2:
                continue
            for flags in range(1 << (len(parts)-1)):
                left = parts[0] | sum(w for i, w in enumerate(parts[1:]) if flags >> i & 1)
                right = v ^ z ^ left
                if not (left & t and right & t):
                    continue
                stats["splits"] += 1
                stats["connected"] += connected
                stats["selected deletion"] += bool(z & t)
                # An adversary can avoid crossing iff each retained set
                # has a conflict admitting a noncrossing tree (or clique).
                def crosses(f):
                    return bool(f & left and f & right)
                tree_cut = all(any(not crosses(f) or f & z for f in fs)
                               for fs in keep.values())
                clique_cut = all(any(not crosses(f) for f in fs) for fs in keep.values())
                if not tree_cut:
                    stats["forced"] += 1
                    continue
                a, b = rank(left), rank(right)
                assert a + b <= c
                if a + b < c:
                    continue
                for x in points(z):
                    if rank(left | x) == a or rank(right | x) == b:
                        continue
                    stats["restorations"] += 1
                    bridge = any(f & x and f & t and crosses(f) for f in bans)
                    if not bridge:
                        assert not clique_cut
                        assert any(all(crosses(f) and f & x for f in fs)
                                   for p, fs in keep.items() if not p & (z ^ x))
                        stats["tree centre"] += 1
                    elif not x & t:
                        assert any(f & x and f & left & t and f & right & t for f in bans)
                        stats["outside bridge"] += 1


if __name__ == "__main__":
    stats = Counter()
    pairs = list(map(sum, combinations(points(31), 2)))
    for mask in range(1 << len(pairs)):
        check(5, {e for i, e in enumerate(pairs) if mask >> i & 1}, stats)
    assert stats["connected"] and stats["forced"] and stats["outside bridge"]
    print(stats)
    cycle = Counter()
    check(7, {1 | 4, 1 | 8, 2 | 16, 2 | 32, 4 | 64, 16 | 64, 8 | 32}, cycle)
    assert cycle["neutral paths"]
    print("Seven-cycle", cycle)
