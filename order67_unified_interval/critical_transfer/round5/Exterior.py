"""Integer checks for Exterior.md. Run python3 -B critical_transfer/round5/Exterior.py."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from hall.Order67HallStreams import floors

# Private.md. At d=8,z=16 we use only the default bound 40.
ZMAX = {8: 17, 9: 13, 10: 8, 11: 5, 12: 2, 13: 0}
PRIVATE = {8: [21], 9: [18, 26, 30], 10: [24, 30, 33, 35], 11: [22, 26]}
EXTRA_ABOVE_THREE = {(9, 11): 3, (10, 6): 3, (10, 5): 5}


def ceiling(d, z, deg, common):
    # Each slot counts bare singles, or one for five marked singles.
    slots = [min(14-d, 13-p) for p in deg]
    upper = sum(slots)
    ix = ZMAX[d] - z
    if ix < len(PRIVATE.get(d, [])):
        upper = min(upper, PRIVATE[d][ix])
    if (d, z) in EXTRA_ABOVE_THREE:
        upper = min(upper, sum(min(c, 3) for c in slots) + EXTRA_ABOVE_THREE[d, z])
    if common and (d, z) == (12, 2):
        # At most ten double groups in the presence of a common neighbour.
        upper = min(upper, 22)
    return upper


def clipped(deg, common):
    d = len(deg)
    return min(max(q, 2*q - ceiling(d, z, deg, common))
               for z in range(ZMAX[d]+1) for q in [41-z])


def main():
    baseline = {d: clipped([8]*d, False) for d in ZMAX}
    assert baseline == floors(26, 1, 0) == {8:25, 9:30, 10:37, 11:43, 12:54, 13:69}
    shared = {d: clipped([8]*d, True) for d in ZMAX}
    assert shared == {**baseline, 12:56}
    print("d basic_floor common_floor excess_cap profiles basic_pass common_pass refined_pass")
    for d in ZMAX:
        tallies = Counter()
        for deg in combinations_with_replacement(range(8, 13), d):
            tallies["all"] += 1
            s = sum(p-8 for p in deg)
            if 5*d-s < baseline[d]:
                continue
            tallies["base"] += 1
            if 5*d-s < shared[d]:
                continue
            tallies["common"] += 1
            n10, n11, n12 = map(deg.count, [10, 11, 12])
            test = not (d == 9 and s == 15 and n11+n12)
            test &= not (d == 10 and s == 13 and n11+n12 and n10+2*n11+3*n12 > 3)
            test &= not (d == 11 and s + n11 + 2*n12 > 12)
            if 5*d-s < clipped(deg, True):
                assert not test
                continue
            assert test
            tallies["refined"] += 1
        print(d, baseline[d], shared[d], 5*d-shared[d],
              *(tallies[t] for t in ("all", "base", "common", "refined")))


if __name__ == "__main__":
    main()
