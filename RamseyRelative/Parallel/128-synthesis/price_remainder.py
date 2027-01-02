"""Local checks for PriceRemainder using actual rank profiles, no Ramsey tables."""
from fractions import Fraction
from itertools import combinations
from math import ceil, floor

from shared_diamond_payments import forbidden, safe, sets, top


def profiles(v, edges):
    fs, best, rank = {}, {}, {}
    for w in map(frozenset, sets(v)):
        fs[w] = forbidden(w, edges)
        best[w] = top(w, fs[w])
        rank[w] = len(next(iter(best[w])))
    return fs, best, rank


def matching(left, right, f):
    if not left:
        return 0
    x = next(iter(left))
    a = left-{x}
    return max([matching(a, right, f)] +
               [1+matching(a, right-{y}, f) for y in right
                if frozenset((x, y)) in f])


def check(v, edges):
    fs, best, rank = profiles(v, edges)
    c0 = rank[v]
    totals = [0]*5
    for r in range(1, c0+1):
        price = min(len(v-h) for h in rank if rank[h] <= c0-r)
        for R in range(r, c0+1):
            rate = Fraction(price, R)

            def value(h):
                return rate*min(R, c0-rank[h])-len(v-h), len(h)

            h = max(rank, key=value)
            c, z = rank[h], v-h
            k = c0-c
            assert k < r and (not z or len(z) < rate*k)
            lost = {e for e in fs[h]-fs[v] if len(e) == 2}
            f = lost.copy()
            for e in lost:
                if len(next(iter(top(h, fs[v] | (f-{e}))))) <= c:
                    f.remove(e)
            for e in f:
                assert any(len(a) == c+1 and e <= a and safe(a, fs[v] | (f-{e}))
                           for a in sets(h))
            totals[0] += len(f)
            for g in rank:
                w, restore = h-g, g-h
                m = len(w)-len(restore)
                if m >= rate*(R-k):
                    continue
                assert rank[g] >= c-floor(m/rate)
                if m < 0:
                    assert rank[g] > c-m/rate
                    totals[1] += 1
                for t in best[g]:
                    used = {e for e in f if e <= t}
                    assert all(any(e | {u} in fs[v] for u in restore) for e in used)
                    assert len(t & restore)+len(t & h)-len(next(iter(top(t & h, used)))) >= rank[g]-c
                    if restore:
                        continue
                    for p in sets(w):
                        if not safe(t | p, fs[v]):
                            continue
                        a = c-len(t)
                        cover = len(t | p)-len(next(iter(top(t | p, f))))
                        assert cover >= len(p)-a
                        totals[2] += 1
                        if not safe(p, f):
                            continue
                        matched = matching(p, t, f)
                        assert matched >= len(p)-a
                        totals[3] += matched
                if restore:
                    continue
                for p in sets(w):
                    if not safe(p, f) or not all(safe(p | s, fs[v])
                            for s in sets(g) if safe(s, fs[g])):
                        continue
                    for j in range(1, min(len(p), R-k)+1):
                        if len(w) >= rate*j:
                            continue
                        for a in sets(p):
                            if len(a) >= j:
                                adj = {x for x in g if any(frozenset((x, u)) in f for u in a)}
                                assert len(adj) >= len(a)-j+ceil(rate*j-len(w))
                                totals[4] += 1
    return totals


def cone():
    # A cone with five copies of its triangle-free base joined through the apex.
    base = frozenset(range(8))
    cycle = [(i, (i+1) % 8) for i in base]+[(i, i+4) for i in range(4)]
    # Enforce the edge-minimality hypothesis of the construction.
    for e in cycle.copy():
        remaining = [a for a in cycle if e != a]
        if len(next(iter(top(base, forbidden(base, remaining))))) == 3:
            cycle = remaining
    apex = len(base)
    cone_v = base | {apex}
    cone_e = cycle+[(apex, i) for i in base]
    ambient, _, ranks = profiles(cone_v, cone_e)
    rate = Fraction(49, 23)
    assert ranks[cone_v] == 8 and ranks[base] == 3
    optimum = len(base)-rate*ranks[base]
    for w in ranks:
        if apex in w:
            # Use only the surviving base, allowing arbitrary bare apex contacts.
            assert len(w)-rate*(len(w)-1) < optimum
        elif w != base:
            assert len(w)-rate*ranks[w] < optimum
    for e in cycle:
        remaining = [a for a in cycle if e != a]
        assert len(next(iter(top(base, forbidden(base, remaining))))) == 4
    for p in sets(base):
        if safe(p, ambient[base]):
            assert all(safe(p | t, ambient[cone_v]) for t in sets(base-p)
                       if safe(t, ambient[base-p]))


if __name__ == "__main__":
    cone()
    v = frozenset(range(7))
    # Two triangles on one edge and a second triangle with a pendant.
    a = check(v, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
                  (2, 4), (2, 5), (4, 5), (5, 6)])
    b = check(v, [(0, i) for i in range(1, 7)]+[(1, 2), (3, 4), (5, 6)])
    counts = [x+y for x, y in zip(a, b)]
    assert min(counts) > 0
    print("PriceRemainder passed: essential edges, strict swaps, covers, matched edges, expansions", counts)
