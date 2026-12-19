"""Verify exterior caps and the order-29 path screen with exact integers."""
import sys
from itertools import combinations_with_replacement, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions")
root = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(root / 'critical_transfer/round5'),
                str(root / 'simultaneous_selection/round5')]
from Exterior import ZMAX, ceiling
from PathRank import gain

for n, caps in [(28, (17, 17, 17, 16, 8, 0)), (29, (19, 19, 18, 18, 10, 2))]:
    for d in range(8, 14):
        upper = -1
        for deg in combinations_with_replacement(range(8, 14), d):
            lower = min(max(q, 2*q - ceiling(d, z, deg, True))
                        for z in range(ZMAX[d]+1) for q in [67-n-z])
            s = sum(deg)-8*d
            if 5*d-s < lower:
                continue
            upper = max(upper, s)
            if n == 28 and d == 11 and 13 not in deg:
                assert s + deg.count(11) + 2*deg.count(12) <= 16
        assert upper == caps[d-8]
    print('order', n, 'neighbour excess caps', caps)

cases = [(3, 18, 3), (3, 20, 6), (3, 22, 9)]
for r, drop in enumerate((24, 26, 28, 28, 28, 28, 26), 4):
    cases.append((r, drop, 3*r))
gaps = []
for r, drop, bound in cases:
    lower = 760*(29-r-3) + 312
    upper = max(1524*(22-drop+24-sum(K)) +
                sum(gain(k, i) for k, i in zip(K, (1, 2, 1)))
                for K in product(range(5, 13), range(4, 13), range(5, 13))
                if min(K) >= 8-r and 24-sum(K) <= bound)
    assert lower > upper
    gaps.append(lower - upper)
print('order 29 path gaps', gaps)
