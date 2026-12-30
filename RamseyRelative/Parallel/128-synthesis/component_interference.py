"""Local checks for ComponentInterference.md. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, product
from boundary_gain import conflicts, points, subsets, rank_function
from crossing_erasures import components


def check(n, edges, stats):
    v = (1 << n) - 1
    if any(sum(e & x == e for e in edges) == 6
           for x in map(sum, combinations(points(v), 4))):
        return
    bans = conflicts(v, edges)
    rank = rank_function(bans)
    c = rank(v)
    for t in subsets(v):
        if rank(t) != t.bit_count() or not t:
            continue
        parts = list(components(v, [e for e in edges if (e & t).bit_count() == 1]))
        if len(parts) < 2:
            continue
        stats["selections"] += 1
        d = c - t.bit_count()
        for w in parts:
            assert rank(w) <= (w & t).bit_count() + d
            for x in points(w & t):
                ns = sum(e ^ x for e in edges if e & x)
                assert not ns & ~w and rank(ns) == ns.bit_count()
        outside = v ^ t
        # Scan in increasing order so proper subsets have already appeared.
        options = {}
        for p in reversed(list(subsets(outside))):
            if any(p & q == q for q in options):
                continue
            scores = [rank(w & (p | t)) for w in parts]
            if sum(scores) <= c:
                continue
            assert sum(scores) == c + 1
            for w, score in zip(parts, scores):
                assert score >= (w & t).bit_count() + bool(w & p)
            assert all(rank(w & p) == (w & p).bit_count() for w in parts)
            options[p] = set()
            for f in bans:
                if f & p != f:
                    continue
                touched = sum(bool(w & f) for w in parts)
                cross = [e for e in edges if f & e == e and all(e & w != e for w in parts)]
                options[p].update(combinations(cross, touched - 1))
                stats["three pieces"] += touched == 3
            assert options[p]
            stats["minimal additions"] += 1
            stats["triangle choices"] += len(options[p]) > 1
        # Test every projection at once. A cut cover must rule out excess
        # even when each minimal set chooses its representative adversarially.
        for flags in product((False, True), repeat=len(parts)-1):
            left = parts[0] | sum(w for w, take in zip(parts[1:], flags) if take)
            right = v ^ left
            if not right:
                continue
            for w, b in ((left, right), (right, left)):
                for u in subsets(w):
                    if rank(u) != u.bit_count() or u.bit_count() < (w & t).bit_count():
                        continue
                    for y in subsets(b & outside):
                        if rank(b & ~y) + u.bit_count() <= c:
                            continue
                        assert any(all(any(e & u and e & b and not e & y for e in tree)
                                       for tree in choices) for choices in options.values())
                        stats["fixed switches"] += 1
            for z in subsets(outside):
                if rank(left & ~z) + rank(right & ~z) <= c:
                    continue
                assert any(all(any(e & left and e & right and not e & z for e in tree)
                               for tree in choices)
                           for choices in options.values())
                stats["forced cut edges"] += 1
                stats["both sides selected"] += bool(left & t and right & t)


if __name__ == "__main__":
    stats = Counter()
    pairs = list(map(sum, combinations(points(31), 2)))
    for mask in range(1 << len(pairs)):
        check(5, {e for i, e in enumerate(pairs) if mask >> i & 1}, stats)
    assert stats["both sides selected"] and stats["triangle choices"]
    print(stats)
