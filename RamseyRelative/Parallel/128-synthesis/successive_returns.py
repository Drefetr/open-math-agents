"""Local checks for SuccessiveReturns.md, with the original conflicts frozen."""
from itertools import combinations
from functools import lru_cache

from boundary_gain import points, subsets, conflicts


def check(v, graph):
    bans = conflicts(v, graph)

    @lru_cache(None)
    def safe(s):
        return not any(f & s == f for f in bans)

    @lru_cache(None)
    def blocks(w, x):
        demands = [f ^ x for f in bans if f & x and f & w == f]
        ok = [s | x for s in subsets(w ^ x) if all(s & f for f in demands)]
        q = min(map(int.bit_count, ok))
        return q, [s for s in ok if s.bit_count() == q]

    @lru_cache(None)
    def cost(w):
        return {x: blocks(w, x)[0] for x in points(w)}

    @lru_cache(None)
    def best(w, k):
        # No complete sequence gets sentinel v.bit_count()+1.
        if k == 0:
            return 0
        return min([v.bit_count()+1] + [cost(w)[x]+best(w ^ d, k-1)
                    for x in points(w) for d in blocks(w, x)[1]])

    def tight(w, pool, q, k, start):
        assert min(cost(w).values()) >= q
        assert pool.bit_count() >= k*q
        removed = start ^ w
        for z in points(w):
            lost = [f ^ z for f in bans if f & z and (f ^ z) & removed == f ^ z]
            charge = min(t.bit_count() for t in subsets(removed)
                         if all(t & e for e in lost))
            assert charge <= cost(start)[z]-cost(w)[z] <= cost(start)[z]-q
        if k > 1:
            for x in points(pool):
                assert cost(w)[x] == q
                for d in blocks(w, x)[1]:
                    tight(w ^ d, pool & ~d, q, k-1, start)
        counts[3] += 1

    counts = [0, 0, 0, 0]
    for w in subsets(v):
        a = cost(w)
        for x in points(w):
            for d in blocks(w, x)[1]:
                counts[0] += 1
                r = w ^ d
                assert all(not safe(t) or safe(t | x) for t in subsets(r))
                for z in points(r):
                    lost = [f ^ z for f in bans if f & z and (f ^ z) & d == f ^ z]
                    cover = min(t.bit_count() for t in subsets(d) if all(t & e for e in lost))
                    assert a[z] - cost(r)[z] >= cover
        for p in subsets(w):
            n = p.bit_count()
            if not n:
                continue
            total = sum(a[x] for x in points(p))
            q = min(a[x] for x in points(p))
            if n >= 2*q and n % q == 0 and total == n*q and min(a.values()) == q and best(w, n//q) >= n:
                tight(w, p, q, n//q, w)
            for k in range(1, n+1):
                # Test the largest integer bill not already achieved.
                b = min(n, best(w, k))
                counts[1] += 1
                assert k*total >= n*b
                if k == 1 or q >= b:
                    continue
                for x in points(p):
                    if a[x] != q:
                        continue
                    for d in blocks(w, x)[1]:
                        m = (d & p).bit_count()
                        if k*m > n and total > n*q:
                            continue
                        r = w ^ d
                        after = cost(r)
                        new_total = sum(after[z] for z in points(p & r))
                        loss = sum(a[z]-q for z in points(d & p))
                        loss += sum(a[z]-after[z] for z in points(p & r))
                        gain = (n-k*m)*(total-n*q)+(k-1)*loss*n
                        assert gain >= 0
                        assert k*total*(n-m) == n*(q*(n-m)+(k-1)*new_total)+gain
                        low = sum(sorted(after.values())[:b-q])
                        assert low*(n-m) <= new_total*(b-q)
                        assert (k-1)*low >= (b-q)**2
                        counts[2] += 1
                        if k*total == n*b:
                            assert total == n*q and loss == 0
                            for z in points(p & r):
                                assert not any(f & x and f & z for f in bans if f & w == f)
                            for z in points(d & p ^ x):
                                if z | x in bans:
                                    assert not any(z | t in bans for t in points(p ^ x))
    return counts


def tripartite(m):
    # The three classes are symmetric. Remove the first point and the second class.
    classes = [range(i*m, (i+1)*m) for i in range(3)]
    rows = [(x, y, z) for x in classes[0] for y in classes[1] for z in classes[2]]
    d = {0, *classes[1]}
    assert all(d.intersection(t) for t in rows)
    assert all((0, y, z) in rows for y, z in zip(classes[1], classes[2]))
    for k in range(2, 2*m+1):
        assert k*(m+1) - (len(d)+k-1) == (k-1)*m


if __name__ == "__main__":
    v = 31
    pairs = list(map(sum, combinations(points(v), 2)))
    totals = [0, 0, 0, 0]
    for s in subsets((1 << len(pairs))-1):
        graph = {e for j, e in enumerate(pairs) if s >> j & 1}
        if any(sum(e & t == e for e in graph) == 6 for t in (v ^ x for x in points(v))):
            continue
        totals = [a+b for a, b in zip(totals, check(v, graph))]
    print("blocks, pool bounds, gain checks, equality prefixes", *totals)
    for m in range(2, 15):
        tripartite(m)
    print("tripartite controls passed")
