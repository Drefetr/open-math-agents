"""Exhaustive checks for DeficitColouring.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations


def parts(mask):
    t = mask
    while t:
        yield t
        t = (t - 1) & mask
    yield 0


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask -= x


def partitions(row):
    if not row:
        yield ()
        return
    v = row & -row
    for p in partitions(row - v):
        yield (v,) + p
        for i in range(len(p)):
            yield p[:i] + (p[i] | v,) + p[i+1:]


def check_small():
    n = 5
    all_v = (1 << n) - 1
    pairs = [sum(c) for c in combinations(bits(all_v), 2)]
    graphs = rows = tests = 0
    for graph in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if graph >> i & 1]
        if any(sum(e & q == e for e in edges) == 6
               for q in parts(all_v) if q.bit_count() == 4):
            continue
        graphs += 1
        tri = [q for q in parts(all_v) if q.bit_count() == 3
               and sum(e & q == e for e in edges) == 3]
        bare = [e for e in edges if not any(e & q == e for q in tri)]
        safe = {t for t in parts(all_v) if not any(f & t == f for f in bare + tri)}
        rank = {w: max(t.bit_count() for t in parts(w) if t in safe)
                for w in parts(all_v)}

        @lru_cache(None)
        def match(w):
            return max((1 + match(w ^ e) for e in bare if w & e == e), default=0)

        a = rank[all_v]
        e = n - match(all_v) - a
        for row in parts(all_v):
            if not row or any(f & row == f for f in edges):
                continue
            rows += 1
            outside = all_v ^ row
            a0 = rank[outside]
            u = a - a0
            e0 = outside.bit_count() - match(outside) - a0
            traces = [(sum(x for x in bits(row) if t | x in safe), a0-t.bit_count())
                      for t in parts(outside) if t in safe]
            best = 0
            for p in partitions(row):
                tests += 1
                direct = all(sum(not (t & c) for c in p) <= a - t.bit_count()
                             for t in safe)
                coloured = all(allow.bit_count() - sum(bool(allow & c) for c in p)
                               <= u - len(p) + k for allow, k in traces)
                assert direct == coloured
                if direct:
                    best = max(best, len(p))
            assert (u + e - e0) // (1 + e) <= best <= u
    print(graphs, "K4-free graphs,", rows, "rows,", tests, "partitions")


def check_family(s):
    # For a given centre support the strongest test fills it and takes z.
    w = [2*s]*4 + [s]
    edges = [(i, (i+1) % 5) for i in range(5)]
    counts = [3*s//2, s//2, 3*s//2, s//2, s//2]
    assert all(counts[i-1] + counts[i] == w[i] for i in range(5))
    early = [2*s, 0, 2*s, 0, 0]
    blocked = [0]*5
    total = 0
    first = []
    for mask in range(32):
        active = {i for i in range(5) if mask >> i & 1}
        if any(i in active and j in active for i, j in edges):
            continue
        d = sum(w[i] for i in active)
        k = 4*s - d

        def collisions(pairs):
            return sum(c for c, (i, j) in zip(pairs, edges)
                       if i not in active and j not in active)

        if collisions(early) > k:
            first.append(k)
        assert collisions(counts) <= s//2 + k
        if len(active) == 2:
            for i in active:
                blocked[i] += 1
            total += d
    assert min(first) == s and blocked == [2]*5 and total == 18*s
    assert 18*s - sum(counts) == (18*s + total//2)//2


if __name__ == "__main__":
    check_small()
    for scale in range(2, 102, 2):
        check_family(scale)
    print("50 even scales checked")
