"""Local checks for SignedReturns.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations
from random import Random
from boundary_gain import points, subsets
from directed_returns import direct, paths
from joint_precolouring import base, bits, edge, neighbours, projection


def live(n, clauses):
    pair = lambda i: 3 << (2*i)
    vertices = (1 << (2*n))-1
    links = {pair(i) for i in range(n)}
    for scope, bad, source in clauses:
        options = sum(1 << (2*(x.bit_length()-1) + int(bool(x & bad))) for x in points(scope))
        if scope.bit_count() == 1:
            vertices &= ~options
        else:
            links.add(options)
    links = [f for f in links if f & vertices == f]
    adj = {x: sum(f ^ x for f in links if f & x) for x in points(vertices)}

    @lru_cache(None)
    def compute(v):
        if not v:
            return 0, 0
        x = v & -v
        rest = v ^ x
        alpha, nu = compute(rest)
        alpha = max(alpha, 1+compute(rest & ~adj[x])[0])
        for y in points(adj[x] & rest):
            nu = max(nu, 1+compute(rest ^ y)[1])
        return alpha, nu

    alpha, nu = compute(vertices)
    return n-alpha, n-vertices.bit_count()+nu


def orient(n, clauses):
    peak, balanced = 0, False
    for flip in range(1 << n):
        mono = []
        for v, bad, src in clauses:
            new = bad ^ (v & flip)
            if v.bit_count() == 1 or 0 < new < v:
                mono.append((v, new, src))
        peak = max(peak, paths(n, mono))
        balanced |= len(mono) == len(clauses)
    return peak, balanced


def chord_price(n, clauses):
    # First enforce every sign-zero edge. Extend a spanning forest
    # greedily by consistent parity equations, recording the other tips.
    dead = {(scope, bad) for scope, bad, _ in clauses if scope.bit_count() == 1}
    binary = [(bad in (0, scope), scope, tip) for scope, bad, tip in clauses
              if scope.bit_count() == 2 and all((x, bad & x) not in dead for x in points(scope))]
    orientations = list(range(1 << n))
    triples = []
    for sign, scope, tip in sorted(binary):
        kept = [f for f in orientations if (f & scope).bit_count() % 2 == sign]
        if kept:
            orientations = kept
        else:
            assert sign and tip
            triples.append(scope | (tip << n))
    return min(z.bit_count() for z in subsets((1 << (n+3))-1)
               if all(f & z for f in triples))



def verify():
    rng = Random(128)
    states = unbalanced = positive_gap = 0
    for n in range(1, 6):
        vs = (1 << n)-1
        for _ in range(75):
            clauses = []
            for x in points(vs):
                for bad in (0, x):
                    if rng.randrange(4) == 0:
                        clauses.append((x, bad, rng.choice((1, 2, 4, 3, 5, 6))))
            for x, y in combinations(points(vs), 2):
                for bad in (0, x, y, x | y):
                    if rng.randrange(3) == 0:
                        clauses.append((x | y, bad, rng.choice((1, 2, 4) if bad in (0, x | y)
                                                               else (0, 1, 2, 4))))
                        if rng.randrange(5) == 0:
                            clauses.append((x | y, bad, 2))
            exact, forced_balance, chord_bound = 2*n, 2*n, 2*n
            for lost in subsets(7):
                remaining = [c for c in clauses if not c[2] & lost]
                cost, matching = live(n, remaining)
                peak, balanced = orient(n, remaining)
                assert peak == matching <= cost == direct(n, remaining)
                assert not balanced or peak == cost
                states += 1
                unbalanced += not balanced
                positive_gap += peak < cost
                exact = min(exact, lost.bit_count()+cost)
                chord_bound = min(chord_bound, lost.bit_count()+peak+chord_price(n, remaining))
                for k in subsets(vs):
                    charge = lost.bit_count()+k.bit_count()
                    if charge >= forced_balance:
                        continue
                    residual = [c for c in remaining if not c[0] & k]
                    p, ok = orient(n, residual)
                    if ok:
                        forced_balance = min(forced_balance, charge+p)
            assert exact <= forced_balance and exact <= chord_bound
    print(states, "states,", unbalanced, "unbalanced,", positive_gap, "positive gaps")


def bans(v, graph):
    # Enumerate triangles via common neighbours, counting each edge only once.
    result = set()
    adj = {x: neighbours(x, graph) for x in points(v)}
    for f in graph:
        if f & v != f:
            continue
        i, j = points(f)
        common = adj[i] & adj[j] & v
        if not common:
            result.add(f)
        result.update(f | z for z in points(common))
    return result


def two_cycles():
    n = 10
    g = set(base)
    s, t = 2899, 2772
    w = contacts = 0
    common = bits(*range(72, 89))
    s |= common
    t |= common
    expected = set()
    clauses = []
    for i in range(n):
        j = i-i%5+(i+1)%5
        x = 12+6*i
        u, a, d, r, z = range(x+1, x+6)
        side = int(i >= 5)
        ends = x+side, 12+6*j+side
        g.update(bits(l, k) for l, k in (ends, (ends[0], r), (ends[1], r),
                                         (u,z), (x,u), (7,a), (a,d), (d,x)))
        expected.update((bits(*ends, r), bits(u,z)))
        clauses.extend(((bits(i), 0, bits(2*i)),
                        (bits(i,j), 0 if side else bits(i,j), bits(2*i+1))))
        s |= bits(a,x)
        t |= bits(d,u)
        w |= bits(x,u)
        contacts |= bits(r,z)
    g.update(i | j for i in points(common) for j in points(contacts))
    v = bits(*range(89))
    assert not any(f & t == f for f in bans(v ^ edge, g))
    assert not any(f & s == f for f in bans(v, g - {edge}))
    assert not t & neighbours(1, g) & neighbours(2, g)
    original = bans(v, g)
    opts = projection(original, s & t, t & ~s, s & ~(t | edge | bits(8)))
    assert all(all(p & w != p or p in original for p in row) for row in opts)
    rset = contacts | (s & 4095 & ~1) | bits(*(14+6*i for i in range(n)))
    assert not any(f & rset == f for f in bans(v ^ w, g))
    assert t.bit_count()-rset.bit_count() == 7
    assert {f for f in original if f & w and f & rset and f & (w | rset) == f} == expected
    assert live(n, clauses) == (3, 2)
    assert orient(n, clauses) == (2, False)
    assert chord_price(n, clauses) == 1
    print("Two cycles: exact 3, path packing 2, live chord charge 1")


if __name__ == "__main__":
    verify()
    two_cycles()
