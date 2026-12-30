"""Checks for MinimumTop.md. Run with assertions enabled."""
from itertools import combinations
from math import comb
from boundary_gain import conflicts, points, subsets


def check(v, g):
    def safe_sets(w):
        bans = conflicts(w, g)
        return [s for s in subsets(w) if not any(f & s == f for f in bans)]

    def edges(s):
        return sum(e & s == e for e in g)

    safe = safe_sets(v)
    c = max(map(int.bit_count, safe))
    tops = [s for s in safe if s.bit_count() == c]
    h = min(map(edges, tops))
    bans = conflicts(v, g)
    active = {}
    for y in subsets(v):
        if any(s.bit_count() == c for s in safe_sets(v ^ y)):
            active[y] = {e for e in g if not e & y and e not in conflicts(v ^ y, g)}
    checks = [0, 0, 0, 0]
    for t in tops:
        if edges(t) > h:
            continue
        o = v ^ t
        rows = {}
        owners = {w: 0 for w in points(o)}
        for i in points(t):
            opt = sum(w for w in points(o) if i | w in g and not any(
                      f & i and f & o == w for f in bans))
            rows[i] = opt
            chosen = max((s & opt for s in tops if s & i), key=int.bit_count)
            assert not edges(chosen)
            for w in points(o ^ chosen):
                if i | w in g:
                    owners[w] |= i
        savings = {i: max((s & opt).bit_count() for s in tops if s & i)
                   for i, opt in rows.items()}
        a = sum(savings.values())
        total = sum(e & t != 0 and e & o != 0 for e in g)
        assert sum(m.bit_count() for m in owners.values()) == total-a
        for s in tops:
            checks[0] += 1
            r = s & t
            x = s & o
            gain = sum((x & rows[i]).bit_count() for i in points(r))
            assert gain <= a
            assert edges(r) + edges(x) + sum(
                i | w in g and not rows[i] & w
                for i in points(r) for w in points(x)) + gain == edges(s)
        optional = {i | w for i in rows for w in points(rows[i])}
        for y in active:
            free = sum(bool(e & o) and e not in optional for e in active[y])
            pool = t & ~y
            for z in subsets(pool):
                if y | z not in active:
                    continue
                checks[1] += 1
                assert sum(savings[i] for i in points(pool ^ z)) >= h-edges(pool ^ z)-free
            q = pool.bit_count()
            for k in range(1, q):
                if not all(y | z in active for z in subsets(pool) if z.bit_count() == k):
                    continue
                checks[2] += 1
                need = max(0, h-edges(pool)-free)
                assert a >= need + k*((need+q-k-1)//(q-k))
                assert a*(q-k)*(q-1) >= q*(q-1)*(h-free)-(q-k)*(q-k-1)*edges(pool)
        n = len(owners)
        if not n:
            continue
        for d in range(1, c):
            checks[3] += 1
            lo, extra = divmod(total-a, n)
            def cost(m):
                return comb(c, d)-comb(c-m, d)
            actual = 0
            for p in subsets(t):
                if p.bit_count() != d:
                    continue
                deleted = p | sum(w for w in owners if owners[w] & p)
                assert not any(f & p and not f & (deleted ^ p) for f in bans)
                actual += (deleted ^ p).bit_count()
            assert actual == sum(cost(m.bit_count()) for m in owners.values())
            assert actual <= (n-extra)*cost(lo) + (extra*cost(lo+1) if extra else 0)
    return checks


if __name__ == "__main__":
    v = 31
    pairs = list(map(sum, combinations(points(v), 2)))
    totals = [0]*4
    for mask in subsets((1 << len(pairs))-1):
        graph = {e for j, e in enumerate(pairs) if mask >> j & 1}
        if any(sum(e & u == e for e in graph) == 6 for u in (v ^ x for x in points(v))):
            continue
        totals = [a+b for a, b in zip(totals, check(v, graph))]
    print("exchanges, seed constraints, spread bounds, mean bills", *totals)
