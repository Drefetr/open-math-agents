"""Structural controls for Supplement.md. Run with python -B."""
from pathlib import Path
from itertools import combinations
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import build, audit, independent, edge, mask, members, price, safe

if not __debug__:
    raise RuntimeError("assertions required")


def one(bits):
    return bits & -bits


def join(g, X, Y, add=True):
    for i in members(X):
        for j in members(Y):
            if add:
                edge(g, i, j)
            else:
                assert g[i] & mask(j)
                g[i] ^= mask(j)
                g[j] ^= mask(i)


def check(t, count, flip):
    g, A, B, H0, T, blocks, su, sx = build(t, True)
    V = (1 << len(g)) - 1
    D = V & ~32767
    p = mask(15)
    c, d, _ = blocks[0]
    q0, q1, *rest = [mask(i) for i in members(T)]
    J = sum(rest[:count])
    A1 = A & g[next(members(q0))]
    a1 = one(A1)
    b1 = one(B & g[next(members(q0))])
    h = one(H0)
    hinge = one(J) or one(H0 ^ h)
    H = H0 | p | J
    join(g, h, b1)
    join(g, J, H0 | mask(2, 5), False)
    join(g, J, mask(3, 4) | su)
    if flip:
        join(g, hinge, a1)

    audit(g, V)
    assert safe(g, V, 63) and not g[1] & g[15]
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert (j | k) == 32767 and i == mask(0, 1, 2, 5, 6, 15) | T
    assert j.bit_count() == k.bit_count() == 9
    assert H == g[3] & g[4] & D and T == g[0] & g[1] & D
    assert g[16] & (T | su | sx | a1 | b1) == T | su | sx | a1 | b1

    def adjacent(X, Y):
        return all(g[v] & Y == Y for v in members(X))

    assert adjacent(q0, a1 | b1 | su | sx | h)
    assert adjacent(q1, su | sx | h) and adjacent(h, b1)
    assert adjacent(J, su)

    def blocks(E, n):
        assert safe(g, D, E)
        assert all(not safe(g, V, E | mask(*roots))
                   for roots in combinations(range(7), n))

    blocks(q1, 5)
    blocks(a1 | b1, 5)
    blocks(h | q0 | su | sx, 4)
    for v in (q1, b1):
        for w in (c, d):
            blocks(p | v | w, 4)
            assert independent(g, p | v | w)
    blocks(p | q0 | sx, 4)
    if flip:
        assert adjacent(hinge, a1)
        return

    first, second = H | A1, T | p | c | (A ^ A1)
    assert independent(g, first) and independent(g, second)
    P = mask(2, 3, 5)
    F = P | mask(4)
    for avoid, roots in [(0, P), (first, F), (second, mask(6, 1, 3, 5)),
                         (first | second, F | mask(1))]:
        for size in range(3):
            for pts in combinations(members(D & ~avoid), size):
                E = mask(*pts)
                assert not safe(g, D, E) or safe(g, V, E | roots)


for t in (21, 24, 32):
    for count in (0, 1, 2):
        check(t, count, False)
        check(t, count, True)
    print(t, "3 repairs, 3 obstruction checks")
