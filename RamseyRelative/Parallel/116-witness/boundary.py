"""Check the separator arithmetic of README section 7, Python 3.10+."""
from itertools import combinations_with_replacement

# Each entry is (least deletions in the bin, guaranteed ambient rank).
bins = [(0, 7), (1, 6), (2, 5), (4, 4), (9, 3), (12, 2), (15, 1), (17, 0)]


def merge(weights):
    if len(weights) == 1:
        return 0
    left = 1 << ((len(weights) - 1).bit_length() - 1)
    a, b = weights[:left], weights[left:]
    assert sum(a) >= sum(b)
    return merge(a) + merge(b) + sum(b) + 1 + int(len(b) >= 2)


def check():
    bounds = [1000] * 15
    count = 0
    for choices in combinations_with_replacement(bins, 14):
        d = sum(cost for cost, _ in choices)
        big = [r for _, r in choices if r >= 3]
        k = len(big)
        if k < 2:
            bounds[k] = min(bounds[k], d)
            continue
        gain = sum(i.bit_count() * r for i, r in enumerate(big))
        gain += k - 1 + k // 2 - 1
        assert gain == merge(big)
        gain += sum(r + 1 for _, r in choices if 0 < r < 3)
        for e in range(8):
            outside = 0 if e == 7 else max(2, 7 - e)
            need = max(d + e, gain + outside + 1 - 15)
            bounds[k] = min(bounds[k], need)
            count += 1
    print("Cases with at least two large blocks", count)
    print("Bounds by k", *bounds)
    print("Minimum", min(bounds), "matching", (min(bounds) + 2) // 3)
    print("Gain on fourteen intact interiors", merge([7] * 14))
    assert min(bounds) == 79 and merge([7] * 14) == 194


if __name__ == "__main__":
    check()
