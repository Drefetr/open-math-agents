"""Run with python -B. Independent controls for FreeReturns.md."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import audit, build, edge, independent, mask, members, safe

if not __debug__:
    raise RuntimeError("assertions required")


def one(bits):
    return bits & -bits


def run(t, k):
    g, A, B, H0, T, blocks, su, sx = build(t, True)
    V = (1 << len(g)) - 1
    D = V & ~32767
    c, d, _ = blocks[0]
    p = mask(15)
    q0, q1, *rest = list(members(T))
    J = mask(*rest[:k])
    A1 = A & g[q0]
    a1, b1 = one(A1), one(B & g[q0])
    h = one(H0)
    j = one(J) or one(H0 ^ h)
    spare = one(H0 & ~(j | h))

    def links(X, Y):
        for i in members(X):
            for m in members(Y):
                edge(g, i, m)

    links(h, b1)
    for i in members(J):
        for m in members(H0 | mask(2, 5)):
            assert g[i] & mask(m)
            g[i] ^= mask(m)
            g[m] ^= mask(i)
    links(J, mask(3, 4) | su)
    links(j, a1)
    audit(g, V)
    P, W = mask(2, 3, 5), mask(6, 1, 3, 5)
    five = P | mask(4, 1)
    Y, L = mask(7, 8, 9, 10), mask(11, 12, 13, 14)
    assert independent(g, Y | L)

    def output(left, right):
        f = [row & D if i >= 15 else 0 for i, row in enumerate(g)]
        for i, row in enumerate((left, right)):
            for m in members(row):
                edge(f, i, m)
        audit(f, D | 3)
        return f

    def verify(f, sites, add, avoid=0):
        # A failure involves at most two retained points.
        for size in range(3):
            for pts in combinations(members(D & ~avoid), size):
                E = mask(*pts)
                if safe(f, D | 3, sites | E):
                    assert not E & add and safe(g, V, E | add)
                    assert add.bit_count() >= 3 + sites.bit_count()

    for group in (Y, L):
        assert len({g[i] & D for i in members(group)}) == 1
    private = output(g[7] & D, g[11] & D)
    for sites, add in enumerate((P, Y, L, Y | L)):
        verify(private, sites, add)

    left = T | p | c | (A ^ A1)
    right = (H0 & ~j) | p | c | A1 | su
    assert independent(g, left) and independent(g, right)
    f = output(left, right)
    verify(f, 0, P)
    verify(f, 1, W)
    verify(f, 2, W)
    verify(f, 3, five, 0 if k else j)
    if k:
        return
    assert spare & right and not g[next(members(spare))] & D & ~(left | right)
    verify(f, 3, W | spare)

    # Local certificate for arbitrary two rows on the seven-label menu.
    def adj(X, Z):
        assert all(g[i] & Z == Z for i in members(X))

    def block(E, n):
        assert safe(g, D, E)
        assert all(not safe(g, V, E | mask(*r))
                   for r in combinations(range(7), n))

    q, f1 = mask(q0), mask(q1)
    adj(c, d)
    for b in (f1, b1):
        for e in (c, d):
            assert independent(g, p | b | e)
            block(p | b | e, 4)
    assert independent(g, p | q) and independent(g, p | sx)
    block(p | q | sx, 4)
    adj(f1, h | j | su | sx)
    adj(q, a1 | b1)
    block(f1, 5)
    block(h | q | su | sx, 4)
    for pair in (a1 | b1, j | b1, h | a1):
        assert independent(g, pair)
        block(pair, 5)
    adj(h, b1)
    adj(j, a1)
    a0 = one(A & g[next(members(h))] & g[next(members(b1))])
    b0 = one(B & g[next(members(a1))] & g[17])
    assert a0 and b0
    adj(a0, b0 | b1 | h)
    adj(b0, a1)
    block(h | a0, 5)
    block(h | b0, 5)


for size in (21, 24, 32):
    for count in (0, 1, 2):
        run(size, count)
    print(size, "private 3, seven alone 2, one insertion 1, exclusion certificate 1")
