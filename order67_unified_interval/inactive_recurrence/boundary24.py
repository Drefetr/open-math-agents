"""Independent integer replay for Boundary24.md. Run with Python 3.10+."""
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Enable assertions for the numerical proof.")

# All prices, payments and gaps use twentieths.
PRICES = {
    2: ((0, 80, 80), 120, 20),
    3: ((80, 90, 95), 150, 10),
    4: ((80, 87, 92), 144, 10),  # f >= 4
}
FLOORS = (53, 66, 77)


def bill(x, y, f):
    assert max(x, y) <= 9
    if f == 2:
        assert x == y == 9
        return 20
    return {(8, 8): 12, (8, 9): 20, (9, 8): 10, (9, 9): 15}[x, y]


def patterns(degrees, common, adjacent, f, triple):
    """Enumerate potentially blocked enlargements, aggregating by maximum."""
    options = []
    for (i, j), h in common.items():
        if (i, j) in adjacent or h >= 2:
            continue
        x, y = degrees[i], degrees[j]
        if max(x, y) == 10:
            return
        choices = []
        # b_i means the edge from i to the unique common neighbour is bare.
        for bi in range(1 + int(x == 9 and h == 1)):
            for bj in range(1 + int(y == 9 and h == 1)):
                choices.append((i, j, bi, bj))
        options.append(choices)

    for choices in product(*options):
        pay = [0] * len(degrees)
        bare = [0] * len(degrees)
        bad = 0
        for i, j, bi, bj in choices:
            x, y = degrees[i], degrees[j]
            if not bj:
                pay[i] = max(pay[i], bill(x, y, f))
            if not bi:
                pay[j] = max(pay[j], bill(y, x, f))
            bare[i] += bi
            bare[j] += bj
            bad += bi * bj
        # If no common triple, repeated occurrences require distinct edges.
        if not triple and max(bare) > 1:
            continue
        yield sum(pay) + PRICES[f][2] * bad


def verify_small(degrees, f, target):
    """Enumerate exact pairwise-only and triple regions, unlike the hand bound."""
    k = len(degrees)
    pairs = list(combinations(range(k), 2))
    total = sum(degrees)
    values = range(min(degrees) + 1) if k == 3 else [0]
    for triple in values:
        # The saving before single hits and bills is at least 20 * sum(common).
        # Thus the following truncation keeps every potential violation.
        limit = (target - 1) // 20 - len(pairs) * triple
        for regions in product(range(limit + 1), repeat=len(pairs)):
            if sum(regions) > limit:
                continue
            common = {p: value + triple for p, value in zip(pairs, regions)}
            singles = [d - triple for d in degrees]
            for (i, j), value in zip(pairs, regions):
                singles[i] -= value
                singles[j] -= value
            if min(singles) < 0:
                continue
            union = sum(singles) + sum(regions) + triple
            assert total - union + triple == sum(common.values())
            for size in range(k):  # K4-freeness rules out three adjacent pairs
                for adjacent in combinations(pairs, size):
                    forced = {v for pair in adjacent for v in pair}
                    if union + k - len(forced) > 24:
                        continue
                    marked = sum(singles[v] for v in forced)
                    saving = 20 * (total - union + triple) + 4 * marked
                    if saving >= target:
                        continue
                    for payment in patterns(degrees, common, adjacent, f, triple):
                        assert saving + payment >= target, (
                            f, degrees, regions, triple, adjacent, saving, payment, target
                        )


def verify_local(f):
    prices, intercept, _ = PRICES[f]
    for k in range(14):
        for deg in combinations_with_replacement((8, 9, 10), k):
            if f < 4 and (deg.count(8) > f - 2 or deg.count(10) > f):
                continue
            target = sum(prices[d - 8] for d in deg) - intercept
            if k <= 1:
                assert target <= 0
            elif k <= 3:
                verify_small(deg, f, target)
            else:
                # j isolated contacts could account for up to 10*j singles.
                for j in range(k + 1):
                    for union in range(min(sum(deg), 24 - j) + 1):
                        marked = max(0, 2 * union - sum(deg) - 10 * j)
                        assert 20 * (sum(deg) - union) + 4 * marked >= target


def global_gap(f):
    counts = (f - 2, 26 - 2 * f, f)
    prices, intercept, penalty = PRICES[min(f, 4)]
    lower = 20 * sum(n * x for n, x in zip(counts, FLOORS))
    upper = 43 * intercept + 8 * penalty
    for d, (n, p) in enumerate(zip(counts, prices), 8):
        assert 40 * d - p > 0
        upper += n * (13 - d) * (40 * d - p)
    return lower - upper


if __name__ == "__main__":
    for case in PRICES:
        verify_local(case)
    gaps = [global_gap(f) for f in range(2, 14)]
    assert gaps == [240, 5, 16, 36, 56, 76, 96, 116, 136, 156, 176, 196]
    print("109 ambient edges excluded, gaps in twentieths for f=2..13", gaps)
    for m in range(1, 4):
        assert 2 * m - (m * m // 4) >= m + 1
