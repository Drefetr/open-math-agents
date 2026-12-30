"""Run with python -B, Python 3.10+."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import build, cap, audit, safe, independent, members, mask, edge

if not __debug__:
    raise RuntimeError("assertions required")


def check(t):
    g, A, B, H0, Q, blocks, su, sx = build(t, True)
    V = (1 << len(g)) - 1
    D = V ^ ((1 << 15) - 1)
    p, r = mask(15), mask(17)
    H = H0 | p
    c = blocks[0][0]
    A1 = A & g[next(members(Q))]
    B0 = B & g[17]
    P = mask(2, 3, 5)
    four = P | mask(4)

    def transfer(available, added, lost=0):
        # Every new conflict uses at most two retained points.
        available &= ~lost
        assert not available & added
        assert safe(g, V, added)
        for n in (1, 2):
            for points in combinations(members(available), n):
                E = mask(*points)
                if safe(g, D, E):
                    assert safe(g, V, E | added)

    transfer(D, P)
    transfer(D ^ H, four)
    transfer(D & ~(Q | p | c), mask(6, 1, 3, 5))
    transfer(D & ~(H | B | Q), four | mask(0))
    transfer(D & ~(Q | p | A), P | mask(1))
    transfer(D & ~(Q | p | B), P | mask(0))
    assert all(not g[h] & g[i] & D and g[h] & mask(i)
               for h in members(H0) for i in members(A ^ A1))
    assert all(not g[b] & g[i] & D and g[b] & mask(i)
               for b in members(B0) for i in members(A1))
    lost = A1 | su | r
    assert B0.bit_count() > lost.bit_count()
    transfer(D & ~(Q | p | (A ^ A1) | B0), P | B0, lost)
    transfer(D & ~(H | Q), P | Q, mask(16, 17))

    caps = []
    for left, right in [(H | B, Q | p | c), (H, Q | p)]:
        f = [row & D for row in g[15:]]
        f = [0]*15 + f
        for site, row in enumerate((left, right)):
            assert independent(g, row)
            for i in members(row):
                edge(f, site, i)
        assert audit(f, D | 3) == audit(g, D)
        # The other 13 slots are isolated.
        caps.append(cap(f) - 13)
    assert caps == [t+27]*2
    print(t, D.bit_count()+2, *caps)


for size in (21, 24, 32):
    check(size)
