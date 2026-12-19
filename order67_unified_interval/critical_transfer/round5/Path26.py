"""Integer check for Path26.md. Run with python3 -B and assertions enabled."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_crossings():
    prices = {2: (70, 77, 44), 3: (210, 170, 142, 108), 4: (276, 254, 232, 194, 144)}
    for p in range(2, 10):
        for r in range(3):
            target = 328 + 30 * r - 118 * max(4 - p, 0)
            charge = 52 * (p + r) - 156
            if p in prices:
                assert charge + max(prices[p][r:]) <= target
            assert charge <= target + (28 if p == 9 else 0)
    assert 104 * 37 + 276 * 13 + 3 * 28 <= 488 + 1680 * 5


def bound(f, h, t):
    return 328 * f + 30 * h - 118 * max(0, 4 * f + h - 2 * t)


def end(d, h):
    t = 2 * d - 5 + (d - 5) ** 2 // 4
    return bound(d - 1, h, t)


def path_scores():
    for a, b, c in product(range(5, 13), range(4, 13), range(5, 13)):
        vals = []
        for x, y in product(range(1, min(a - 3, b - 2) + 1),
                            range(1, min(c - 3, b - 2) + 1)):
            if (a == 5 and x != 2) or (c == 5 and y != 2):
                continue
            vals.append(end(a, x) + bound(b - 2, x + y, b * b // 4) + end(c, y))
        if vals:
            yield (a, b, c), max(vals)


# k, excess ceiling, R ceiling, individual s ceiling, S ceiling, expected maximum
CASES = (
    (2, 18, 1, 2, 3, 15538),
    (2, 18, 0, 2, 6, 15252),
    (3, 22, 3, 1, 3, 15184),
    (3, 22, 2, 2, 6, 15252),
    (3, 22, 1, 3, 9, 15204),
    (4, 24, 4, 4, 8, 14420),
    (4, 24, 3, 4, 12, 13352),
    (5, 24, 7, 5, 15, 13352),
    (6, 24, 10, 6, 18, 10304),
    (7, 24, 14, 7, 21, 10304),
)


if __name__ == "__main__":
    check_crossings()
    scores = tuple(path_scores())
    print("k,E_Q_max,R_max,s_max,S_max,upper,required")
    for k, eq, r, l, cap, expected in CASES:
        high = max(
            1524 * (eq - 8 * k + 2 * r + min(cap, sum(min(l, 8 - d) for d in degrees)))
            + cost
            for degrees, cost in scores
        )
        need = 760 * (23 - k) + 312
        assert high == expected < need
        print(k, eq, r, l, cap, high, need, sep=",")
