"""Exhaustive integer check of the two deletion paths for 21 high vertices.

The graph lemmas supply the path hypotheses.  This file checks only the
deduction of the five alternatives from those hypotheses, independently of
the population fitting code.  It requires Python 3.10+ and no packages.

T = t + E, where t counts the live vertices and E is their excess above 8.
u counts the live vertices with at least 9 marked neighbours, and delta is
the total bare shortfall from 5 on the live vertices.  W is the sum of the
ordinary and bare degrees after subtracting the star bonus.
"""

from collections import Counter
from itertools import repeat

# Position length uses the triangle-free edge floor on 67 - length vertices.
TRIANGLE = (0, 312, 299, 285, 272, 258, 244, 234)
# Each record gives the coefficients on W, T, E, u, delta, then the minimum.
BOUNDS = {
    "A": (18, 15, 0, 20, 10, 23479),
    "B": (8, 4, 10, 12, 3, 10545),
    "C": (10, 18, 1, 16, 6, 13639),
    "D": (10, 12, 16, 85, 11, 14902),
    "E": (0, 1, 0, 0, 0, 78),
}


def step(k, p, delta, excess):
    """Lower price at step p, starting with p = 0."""
    if k <= 0:
        raise ValueError(f"Nonpositive candidate count {k}")
    loss = min(20, 4 * ((delta + 5 * p) // k), (4 * delta - excess + 28 * p) // k)
    return 36 - loss


def denominator(t, excess, u, length, p, eligible):
    remaining = t if p == 0 else 20 + (3 if eligible else 1) * (length - 1 - p)
    if not eligible:
        return remaining
    if p == length - 1 and t + excess < 31 + 19 * (length - 1):
        return remaining
    return max(remaining - (8 * u + excess) // 7, (7 * remaining - 8 * u + 11) // 12)


def admissible(t, excess, length, eligible):
    before = length - 1
    energy = t + excess
    if eligible:
        return (20 + 3 * before <= t
                and 22 + 19 * before <= energy
                and 108 + 87 * before <= 5 * energy - excess)
    return (20 + before <= t
            and 22 + 9 * before <= energy
            and 98 + 76 * before <= 4 * energy + 5 * excess)


def paths(t, excess, u, eligible):
    """Return all admissible path lengths with the price vector for each."""
    result = {}
    for length in range(1, 8):
        if not admissible(t, excess, length, eligible):
            continue
        if eligible and length > 3:
            raise AssertionError("Unexpected fourth eligible deletion")
        sizes = [denominator(t, excess, u, length, p, eligible) for p in range(length)]
        prices = [4 * TRIANGLE[length]] * (5 * t + 1 - excess)
        for p, k in enumerate(sizes):
            for index, delta in enumerate(range(excess, 5 * t + 1)):
                prices[index] += step(k, p, delta, excess)
        result[length] = prices
    return result


def lowest(paths_by_length, lengths):
    rows = [row for length, row in paths_by_length.items() if length in lengths]
    return list(map(min, zip(*rows))) if rows else []


def main():
    # The E alternative is immediate for T >= 78.  Otherwise t >= 20
    # gives E <= 57. The universal inequality 98 + 76*(i - 1) <=
    # 4*T + 5*E then excludes i >= 8. The eligible inequality
    # 22 + 19*(j - 1) <= T excludes j >= 4.
    minima = {}
    counts = Counter()
    for t in range(20, 47):
        for excess in range(2, 78 - t):
            energy = t + excess
            universal = paths(t, excess, 0, False)
            short = lowest(universal, (1, 2, 3))
            long = lowest(universal, (4, 5, 6, 7))
            any_length = lowest(universal, range(1, 8))
            for u in range(1, min(t, excess) + 1):
                if excess > 5 * u:
                    continue
                if u >= 18:
                    branches = [("D", any_length, repeat(0))]
                else:
                    eligible = paths(t, excess, u, True)
                    early = lowest(eligible, (1, 2))
                    late = lowest(eligible, (3,))
                    branches = [("A", short, early), ("B", long, early), ("C", any_length, late)]
                for name, first, second in branches:
                    # Either path can have any admissible length in this
                    # branch. Take the smaller bound within each family
                    # and then the larger of the two simultaneous bounds.
                    a, b, c, d, e, required = BOUNDS[name]
                    for delta, (x, y) in enumerate(zip(first, second), start=excess):
                        weight = max(x, y)
                        value = a * weight + b * energy + c * excess + d * u + e * delta
                        if value < required:
                            raise AssertionError((name, t, excess, u, delta, weight, value))
                        counts[name] += 1
                        if name not in minima or value < minima[name][0]:
                            minima[name] = (value, energy, excess, u, delta, weight)
    print("case   states   minimum   witness (T, E, u, delta, W)")
    for name in "ABCD":
        minimum, *witness = minima[name]
        if minimum != BOUNDS[name][-1]:
            raise AssertionError(f"Unexpected minimum for case {name}")
        print(f"{name:4} {counts[name]:8} {minimum:9}   {tuple(witness)}")
    print("E holds whenever T >= 78.")


if __name__ == "__main__":
    main()
