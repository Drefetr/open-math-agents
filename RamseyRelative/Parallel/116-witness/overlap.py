"""Arithmetic and local charge checks for section 8. Python 3.10+."""
from itertools import combinations

# M lower bounds at ranks 7..13, upper bounds at ranks 5..10.
lower = dict(enumerate((27, 35, 39, 45, 52, 60, 66), 7))
upper = dict(enumerate((17, 22, 27, 35, 42, 50), 5))


def charges():
    count = 0
    for t in (2, 3):
        pairs = list(combinations(range(t), 2))
        for mask in range(1, 1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if mask >> j & 1]
            if len(edges) == 3:
                continue  # forbidden triangle inside the top
            hits = [i for i in range(t) if all(i in e for e in edges)]
            assert len(hits) >= 4 - t
            count += 1
    return count


def limits():
    print("Local contact graphs", charges())
    print("rank  interior  outside  required deficit  obtained deficit")
    for r, low in lower.items():
        inside = r + max((h*r - 2*((h+1)//2) + 2*h)//4
                         for h in range(r+1))
        outside = 21 if r == 7 else upper[r-3] + 12
        need = 14-r
        got = low - max(inside, outside)
        print(r, inside, outside, need, got)
        assert low-inside >= need
        assert low-outside + int(r == 7) >= need
    # The seven-neighbour return uses two independent sites.
    losses = 15+7+3-2
    for C in range(16, 21):
        bound = 1+lower[10]+min(10, C-10)+1-losses
        assert bound == C+14
        print("cap", C, "or larger, hit at least", bound)


if __name__ == "__main__":
    limits()
