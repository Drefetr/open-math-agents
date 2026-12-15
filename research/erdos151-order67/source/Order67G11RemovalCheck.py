"""Replay the two graph-deletion lower bounds by direct enumeration.

Order67G11RemovalBound.lean uses a separate, kernel-checked subdivision
of boxes. This script exhausts the small integer parameters instead.
"""
from functools import lru_cache
from Order67G11TriangleLift import lifted_rows


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    tri = lifted_rows()[13]
    assert [tri[67-i] for i in range(1, 8)] == [310, 296, 284, 271, 258, 244, 234]

    @lru_cache(None)
    def cost(i, k, d, e):
        assert i > 0 and k > 0 and d >= e
        return 4 * tri[67-i] + sum(
            36 - min(20, 4 * ((d + 5*r)//k), 2 * ((2*d - e + 18*r)//k))
            for r in range(i))

    # The alternatives T >= 78 and g >= 140 already discharge two cases.
    # For T <= 77, the final 20 vertices give E <= 57. The two final
    # potential inequalities then give i <= 7 and j <= 3 respectively.
    count = 0
    gap = None
    wins = [0, 0, 0]
    for q in range(1, 20):
        # All targets are increasing in g. Within one quotient, the
        # smallest possible g has the same candidate denominator.
        g = max(9, 7*q)
        for e in range(max(2, (g+8)//9), 58):
            for i in range(1, 8):
                for j in range(1, 4):
                    t = max(20 + i-1 + e, 22 + 9*(i-1), (98 + 76*(i-1) - 5*e + 3)//4,
                            20 + 3*(j-1) + e, 22 + 19*(j-1), (108 + 87*(j-1) + e + 4)//5)
                    if t > min(77, 47+e):
                        continue
                    # At d = 129 both losses have saturated at 20 for
                    # every k <= 20. Larger shortfalls only help A, B, C.
                    assert 4*(129//20) >= 20 and 2*((2*129-e)//20) >= 20
                    for d in range(e, 130):
                        w = max(cost(i, 20, d, e), cost(j, 20-q, d, e))
                        slacks = (30*w + 21*t + 3*g + 20*d - 38608,
                                  14*w + 16*t + 16*e + 4*g + 7*d - 18896,
                                  18*w + 75*t + 4*g + 17*d - 27023)
                        best = max(slacks)
                        assert best >= 0, (w, t, e, g, d, i, j, slacks)
                        gap = best if gap is None else min(gap, best)
                        wins[slacks.index(best)] += 1
                        count += 1
    assert count > 0
    print("Verified", count, "parameter combinations, minimum largest slack", gap)
    print("Maximizers A, B, C", *wins)


if __name__ == "__main__":
    check()
