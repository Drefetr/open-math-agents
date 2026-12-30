"""Local counterexample to unrestricted choice of the exceptional returns.
Run python -B fourth.py with Python 3.10+ and assertions enabled.
"""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions required")

from hub import (EXCEPTIONAL, GUARD, audit, edge, guard, independent, mask,
                 members, output, price, safe, subsets, verify)


def join(g, X, Y):
    assert not X & Y
    for x in members(X):
        for y in members(Y):
            edge(g, x, y)


def cycle(g, parts):
    for i, part in enumerate(parts):
        join(g, part, parts[i-1])


def host(m):
    assert m >= 5
    g, A, B, H0, Q, blocks, _, _ = guard.build(21, True)
    a0 = A & -A
    q = list(members(Q))
    C, E, _ = blocks[2]
    W = C | E
    Bprime = B & g[11]
    assert W.bit_count() == Bprime.bit_count() == 10
    # Replace just W-W and W-B' edges. Keep L,z,e_L complete to W.
    for s in members(W):
        g[s] &= ~(W | Bprime)
    for b in members(Bprime):
        g[b] &= ~W

    def parts(X):
        labels = list(members(X))
        return [mask(*labels[i:i+2]) for i in range(0, 10, 2)]

    shores = parts(W)
    colors = parts(Bprime)
    cycle(g, shores)
    for S, T, i in zip(shores, colors, (1, 2, 1, 2, 3)):
        join(g, S, T | a0 | mask(q[i]))

    n = len(g)
    g.extend([0]*m)
    P = mask(*range(n, n+m))
    singles = [mask(i) for i in range(n+1, n+5)]
    cycle(g, [P ^ sum(singles), *singles])
    join(g, P, mask(6, q[0]) | a0)
    return g, (A, B, H0 | mask(15), Q), blocks[0][:2], P, shores, colors


def check_rows(g, classes):
    A, B, H, Q = classes
    V = (1 << len(g))-1
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert i == mask(0, 1, 2, 5, 6, 15) | Q
    assert j == mask(1, 2, 3, 4, 6, 7, 8, 9, 10)
    assert k == mask(0, 3, 4, 5, 6, 11, 12, 13, 14)
    D = V ^ (j | k)
    R = D & ~i
    assert [s.bit_count() for s in (i, j, k, V ^ D, V ^ R)] == [10, 9, 9, 15, 20]
    assert safe(g, V, 63) and g[6] & 63 == 63
    assert A == R & g[1] & g[2] and B == R & g[0] & g[5]
    assert Q == D & g[0] & g[1] and H == D & g[3] & g[4] and not H & Q
    assert g[1] & mask(15) and not g[1] & g[15]
    return D


def site_check():
    F, groups, _ = GUARD
    for I in EXCEPTIONAL:
        assert independent(F, I)
        assert all(F[i] & groups[1] and F[i] & groups[2] for i in members(I))
        assert (I & ~(groups[0] | groups[3])).bit_count() <= 2
    assert F[0] & mask(1)
    # Independent bare neighbours and single-row blocking on an induced C5.
    f = [0]*5
    cycle(f, [mask(i) for i in range(5)])
    ind = [X for X in subsets(31) if independent(f, X)]
    assert all(X | Y != 31 for X in ind for Y in ind)
    full = []
    for X in subsets(31):
        bare = sum(mask(i) for i in members(X) if not f[i] & X)
        if all(pair & bare or pair & X == pair
               for pair in (mask(i, (i+1) % 5) for i in range(5))):
            full.append(X)
    assert full == [31]
    print('C5 independent sets', len(ind), 'single-row solutions', full)


def run(m):
    g, classes, (c, d), P, shores, colors = host(m)
    A, B, H, Q = classes
    V = (1 << len(g))-1
    before = audit(g, V)
    D = check_rows(g, classes)
    sites = list(members(V ^ D))
    intrinsic = audit(g, D)
    assert before-intrinsic == 308+m
    W = sum(shores)
    assert all(g[s] & A and g[s] & Q for s in members(W | P))
    assert g[6] & D == c | d | P
    assert independent(g, B | mask(15))
    assert all(not g[s] & mask(15) for s in members(W))
    # One-copy attempt and optimal two-copy output.
    one = output(g, D, [*classes, 0], GUARD)
    join(one, mask(sites[6]), c)
    join(one, mask(sites[0]), d | P)
    two = one.copy()
    join(two, mask(sites[3]), d | P)
    assert audit(one, V) == intrinsic+m
    assert audit(two, V) == intrinsic+2*m
    verify(g, two, D, sites, *classes)
    # Small witnesses for the failure at the fourth set.
    fourth = mask(*(sites[i] for i in (1, 3, 6, 12)))
    quartets = [mask(*labels) for labels in combinations(sites, 4)]
    assert len(quartets) == 1365
    pair = mask(*list(members(P))[:2])
    assert all(g[r] & g[s] & D for r in members(P) for s in members(g[r] & P))
    assert all(g[r] & g[6] & P for r in members(P))
    assert all(g[r] & P == 0 for r in members(W | B | mask(15)))
    assert safe(g, D, pair) and g[6] & pair == pair and not safe(g, V, pair | mask(6))
    for S, T in zip(shores, colors):
        b = T & -T
        assert b & B
        for s in members(S):
            E = mask(15, s) | b
            assert safe(g, D, E | pair) and safe(one, V, fourth | E | pair)
            assert all(not safe(g, V, E | mask(r)) for r in [1, *range(7, 15)])
            assert not safe(g, V, E | mask(0, 5))
            assert not safe(g, V, E | mask(3, 4))
            possible = [K for K in quartets if safe(g, V, E | K)]
            assert possible and all(K & mask(6) for K in possible)
            assert all(not safe(g, V, E | pair | K) for K in quartets)
    if m == 308:
        caps = tuple(map(guard.cap, (g, one, two)))
        assert caps == (359, 360, 359)
        print('tie caps (host, one, two)', *caps)
        controls(g, D, classes, sites, c, d, P, shores)
    print('m', m, 'order', len(g), 'marks', before, 'intrinsic', intrinsic,
          'one', intrinsic+m, 'two', intrinsic+2*m, 'saving', 308-m)
    print('quartets checked per witness', len(quartets), 'witnesses', W.bit_count(),
          'survivors with hub edge', 0)


def controls(g, D, classes, sites, c, d, P, shores):
    g = g.copy()
    for X, Y in ((shores[0], shores[4]), (shores[4], shores[0])):
        for r in members(X):
            g[r] &= ~Y
    assert check_rows(g, classes) == D
    V = (1 << len(g))-1
    before = audit(g, V)
    out = output(g, D, [*classes, 0], GUARD)
    for i, row in [(6, c), (0, d | P), (1, sum(shores[::2])), (3, sum(shores[1::2]))]:
        join(out, mask(sites[i]), row)
    returns = {I: mask(0, 2, 4, 6) if I & 1 else mask(11, 12, 13, 14)
               for I in EXCEPTIONAL}
    verify(g, out, D, sites, *classes, returns=returns)
    after = audit(out, V)
    assert after == audit(g, D)+P.bit_count() and before-after == 308
    print('path control marks', before, 'to', after, 'saving', before-after)

    W = sum(shores)
    for r in members(W):
        g[r] &= ~W
    assert check_rows(g, classes) == D
    before = audit(g, V)
    out = output(g, D, [*classes, 0], GUARD)
    join(out, mask(sites[0], sites[3]), W)
    verify(g, out, D, sites, *classes, returns=dict.fromkeys(EXCEPTIONAL, mask(11, 12, 13, 14)))
    after = audit(out, V)
    assert after == audit(g, D) and before-after == 308+P.bit_count()
    print('edgeless control marks', before, 'to', after, 'saving', before-after)


if __name__ == '__main__':
    site_check()
    for size in (5, 307, 308, 309):
        run(size)
