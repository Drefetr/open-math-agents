"""Paper-proof controls, Python 3. No solver or graph library required."""
from itertools import combinations, product
from math import comb
from fractions import Fraction


def ceiling():
    # Independent of the Lean calculation. Vary both actual extension counts,
    # all possible numbers of bare-star leaves and all exclusive counts.
    J = ((0,), (4, 4), (13, 10, 10), (26, 20, 18, 16), (46, 36, 31, 27, 26))
    best = [{}, {}]
    count = 0
    for s, row in enumerate(J):
        p = 12-s
        for b, limit in enumerate(row):
            scores = []
            for ell in range(b, limit+1):
                for z in range(b, min(ell, limit-ell)+1):
                    for leaves in range(ell-b+1):
                        if ell-b-leaves >= comb(s-b+3, 3):
                            continue
                        for exclusive in range(min(leaves, b*(s-b+1))+1):
                            scores.append(4*(ell+z)-2*(2*leaves-exclusive))
            for h in range(8, p+1):
                count += 1
                pi_sum = (0, 2, h, h, 2*h)[p-8]
                # Original row terms incl. the exact degree shortfall.
                degree = h*(4*b-2*(12-p-b)) + pi_sum
                value = 8+2*(28-p)*p + max(scores) + degree
                value -= 6*h + 2*(p-h)
                value += 14*(p-h)
                value -= 2*(h*b-p*(s+1-b)-6*b)
                if (h, p, b) == (8, 8, 0):
                    value -= 16
                adjusted = value - 2*b + Fraction(7*(p-h), 6)
                for table, val in zip(best, (value, adjusted)):
                    table[h] = max(table.get(h, 0), val)
    assert count == 35
    for table, expected, slope in zip(best, ((484, 456, 434, 397, 368),
                                              (476, 450, 430, 395, 368)), (25, 23)):
        result = [table[h] for h in range(8, 13)]
        assert tuple(result) == expected
        assert all(v+slope*i <= result[0] for i, v in enumerate(result))
        print("h = 8 through 12", tuple(map(int, result)))
    # The raw bound also gives 8n < 484, so n <= 60.
    possible = [(n, q) for n in (59, 60) for q in range(1, n+1)
                if 8*n*q <= 484*q - 25*16]
    assert min(q for _, q in possible) == 34
    assert all(6*8*n*q > 6*(476*q-23*16)+49*(n-q) for n, q in possible)
    print(count, "degree triples, zero surviving orders >= 59")


def subsets(points):
    for k in range(len(points)+1):
        for choice in combinations(points, k):
            yield set(choice)


def returns(n, edges, A):
    """Direct contact unions and star extensions on one whole component."""
    V = set(range(n))
    N = [{v for v in V if frozenset((x, v)) in edges} for x in V]
    tips = {e: set.intersection(*(N[x] for x in e)) for e in edges}
    bare = {e for e in edges if not tips[e]}
    tris = {e | {z} for e in edges for z in tips[e]}
    safe = [t for t in subsets(V) if not any(f <= t for f in bare | tris)]
    C = max(map(len, safe))
    m = {e: len(tips[e]) for e in A}
    W = sum(m.values())
    doubles = list(m.values()).count(2)
    positive = sum(max(0, x-3) for x in m.values())
    touched = sum(any(e <= t for e in A) for t in tris)
    assert positive-doubles == 3*(touched-len(A))
    surplus = sum(x*(x-3) for x in m.values())
    assert surplus == 3*(positive-doubles)+doubles+sum(max(0, x-3)**2 for x in m.values())
    oriented = [(x, y, tips[e]) for e in A for x, y in (tuple(e), tuple(reversed(tuple(e))))]
    slack = sum(len(t)*(C-len(N[x])) for x, y, t in oriented)
    cover = {}
    independence = {}
    for x, y, t in oriented:
        exterior = N[y] - N[x] - {x}
        choices = [p for p in subsets(exterior)
                   if not any(e <= p for e in edges)
                   and all(frozenset((y, z)) not in bare for z in p)]
        a = max(map(len, choices))
        independence[x, y] = a
        cover[x, y] = [exterior-p for p in choices if len(p) == a]
    gain = 0
    for x, y, t in oriented:
        for z in t:
            extra = independence[x, y] + 1 - len(N[y] & N[z])
            assert extra >= 0
            gain += extra
    tested = 0
    for r in range(1, min(m.values())+1):
        observed = 0
        overlap = 0
        for x, y, t in oriented:
            mult = Fraction(len(t), comb(len(t), r))
            for I in combinations(t, r):
                tested += 1
                roots = {x, *I}
                first = (N[x] | {x}) - (t - set(I))
                family = [cover[x, z] for z in I]
                cheapest = min((set().union(*p) for p in product(*family)), key=len)
                deleted = first | cheapest
                assert roots <= deleted
                for s in safe:
                    if not deleted & s:
                        assert s | roots in safe
                observed += mult*(len(deleted)-1)
                overlap += mult*(sum(len(f[0]) for f in family)-len(cheapest))
        formula = (2*W*((r+1)*C-(5*r+3)) - 2*(2*r+1)*surplus
                   - (r+1)*slack - r*gain - overlap)
        assert observed == formula
    return tested


def hosts():
    # Complete tripartite graphs, one edge removed, or a bare contact added.
    # The altered hosts are retained only if all present edges still have
    # at least two tips before adding the optional bare contact.
    count = tested = 0
    for a, b, c in ((2, 2, 2), (2, 3, 4), (3, 3, 3), (3, 3, 4), (3, 4, 4)):
        groups = [0]*a + [1]*b + [2]*c
        n = len(groups)
        all_edges = {frozenset((u, v)) for u, v in combinations(range(n), 2)
                     if groups[u] != groups[v]}
        for remove in [set(), {frozenset((0, a))}]:
            A = all_edges - remove
            if any(sum(all(frozenset((x, z)) in A for x in e)
                       for z in range(n)) < 2 for e in A):
                continue
            for extra in [set(), {frozenset((0, n))}]:
                tested += returns(n+len(extra), A | extra, A)
                count += 1
    print(count, "tripartite-based controls,", tested, "oriented star choices")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    ceiling()
    hosts()
