"""Memoized arithmetic replay of the Lean comparison recurrence.

Width probes use aggregate tuples only. They do not certify host existence
or exclude any graph.
"""
from functools import cache
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


def lean_table(relative_path, name):
    source = (ROOT / relative_path).read_text(encoding="utf-8")
    start = source.index("[", source.index(f"def {name} "))
    return tuple(map(int, re.findall(r"\d+", source[start:source.index("]", start)])))


SEEDS = {
    12: lean_table("order67_lean/selection32/ReducedFloors.lean", "reduced12"),
    13: lean_table("GeneralAllowance.lean", "strong13Table"),
}


@cache
def comparison_floor(cap, order, seeded):
    table = SEEDS.get(cap, ()) if seeded else ()
    seed = table[order] if order < len(table) else 0
    if seeded and cap == 14 and order >= 73:
        seed = 372
    if order == 0:
        return seed
    if order > cap * (cap + 3) // 2:
        return max(seed, order * order + 1)
    deleted = comparison_floor(cap, order - 1, seeded)
    candidates = (
        max(
            (order * degree + 1) // 2,
            degree + deleted,
            degree * degree + comparison_floor(cap - 1, order - degree - 1, seeded),
        )
        for degree in range(min(cap, order - 1) + 1)
        if order - degree - 1 <= (cap - 1) * (cap + 2) // 2
    )
    return max(seed, order - cap, min(order * order + 1, min(candidates, default=order * order + 1)))


def allowance(cap, witness_order, depth, debt):
    if depth == 0:
        return cap - 8 + debt // witness_order
    slack = debt // (witness_order + depth)
    return 2 * slack + allowance(cap, witness_order, depth - 1, debt + cap - 2 * slack)


def width_probe(order, cap, deletions, excess, debt, pure_excess):
    # Set crossing marks to zero, so marked excess also bounds b here.
    # Use the smallest payment guaranteed across the relaxed b interval.
    k = deletions - 1
    beta = 18
    b_min = beta + 8 * k
    b_max = min(excess, debt)
    payment = min(
        (4 * cap - 16) * deletions
        - 2 * (b - b_min)
        - 2 * allowance(cap, 27, k, debt - b)
        for b in range(b_min, b_max + 1)
    )
    remainder = order - deletions
    upper = (2 * cap - 8) * order + excess + 2 * pure_excess - 2 * debt
    target = 4 * comparison_floor(cap, remainder, True) + payment
    return upper, target, target - upper, max(0, upper - target + 1)


def supporting_line(order, closed_floors):
    """Search integral slopes; Lean checks the selected line separately."""
    candidates = []
    for slope in range((order - 1) // 2 + 1):
        intercept = min(value - slope * degree for degree, value in enumerate(closed_floors))
        denominator = order - 2 * slope
        bound = (order * intercept + denominator - 1) // denominator
        candidates.append((bound, slope, intercept))
    return max(candidates)


def band85():
    """Reproduce the supporting lines and depth budgets of the order-85 band."""
    cap13_extension = [
        supporting_line(
            order,
            [degree**2 + SEEDS[12][min(67, order - degree - 1)] for degree in range(14)],
        )
        for order in range(68, 77)
    ]

    def floor13(order):
        return SEEDS[13][order] if order <= 67 else cap13_extension[min(order - 68, 8)][0]

    rows = []
    margins = []
    for k in range(16):
        order = 84 - k
        row = supporting_line(order, [degree**2 + floor13(order - degree - 1) for degree in range(15)])
        rows.append(row)
        base = 18 + 8 * k
        envelope = max(allowance(14, 27, k, 0), allowance(14, 27, k, 1) - 1)
        budget = 4 * row[0] + 40 * (k + 1) + 2 * base - 2 * envelope
        width = 1700 + (4988 - 4 * base) // 14
        margins.append(budget - width)
    for name, table in [("cap13Extension", cap13_extension), ("cap14At85", rows)]:
        lean_entries = lean_table("GeneralHypothesisEquivalence67.lean", name)
        assert lean_entries == tuple(value for row in table for value in row)
    assert min(margins) == 2
    return cap13_extension, rows, margins


def saturated85_certificate():
    """Replay the integral reserve and the mixed comparison lines."""
    for degree in range(15):
        charge = degree**2 + SEEDS[13][67 - degree]
        assert charge >= 5 * degree + 255
        assert charge >= 5 * degree + 255 + 3 * (degree - 9)

    reserves = []
    margins = []
    for terminal_energy in range(18, 23):
        for debt in range(146, 155):
            for extra in range(5):
                energy = terminal_energy + 128 + 2 * extra
                gap = debt - energy
                if gap < 0:
                    continue
                pure_upper = (4988 - 18 * debt) // 28
                width = 1700 + energy + 2 * pure_upper - 2 * debt
                payment = 808 + terminal_energy - energy - 2 * allowance(14, 27, 16, gap)
                reserve = width - 1196 - payment
                if reserve < 0:
                    continue
                scaled_bare_margin = 4 * (420 + pure_upper - gap - reserve - 431) - (width - 1468)
                reserves.append(reserve)
                margins.append(scaled_bare_margin)

    assert len(margins) == 33
    assert max(reserves) == 8
    assert min(margins) == 2
    assert (68 * 255 + 3 * (431 - 42 * 9) + 57) // 58 == 302
    return len(margins), max(reserves), min(margins)


def order85_high41_certificate():
    order68_rows = 0
    for debt in range(146, 184):
        pure = (4988 - 18 * debt) // 28
        for gap in range(11):
            energy = debt - gap
            upper = 1700 + energy + 2 * pure - 2 * debt
            reserve = upper - 1196 - (808 - 2 * debt)
            if energy >= 146 and reserve >= 0:
                order68_rows += 1
                assert reserve <= 10
                assert upper - 1468 <= 4 * (41 + pure - gap - reserve - 52) + 3

    for degree in range(15):
        charge = degree**2 + SEEDS[13][66 - degree]
        assert charge >= max(6 * degree + 235, 279, 10 * degree + 195)

    margins = []
    second_pass = 0
    for debt in range(154, 169):
        pure = (4988 - 18 * debt) // 28
        for terminal_energy in range(18, 27):
            for extra in range(8):
                energy = terminal_energy + 136 + 2 * extra
                if energy > debt:
                    continue
                payment = 856 + terminal_energy - energy - 2 * allowance(14, 27, 17, debt - energy)
                upper = 1700 + energy + 2 * pure - 2 * debt
                for width_loss in range(19):
                    width = upper - width_loss
                    if width < 1148 + payment:
                        continue

                    def improve(floor):
                        bare = (410 + pure - (debt - energy) - width_loss
                                - (width - 4 * floor - 288) // 4)
                        return max(floor, (15249 + 10 * bare + 66) // 67)

                    first = improve(287)
                    second_pass += 4 * first + payment <= width
                    margins.append(4 * improve(first) + payment - width)
    assert order68_rows == 163
    assert len(margins) == 568
    assert second_pass == 4
    assert min(margins) == 1
    return order68_rows, len(margins), second_pass, min(margins)


def order85_high40_certificate():
    """Replay the relaxed order-67 feedback and rounded-gap coupled bound."""
    for debt in range(146, 184):
        pure = (4988 - 18 * debt) // 28
        for gap in range(11):
            energy = debt - gap
            upper = 1700 + energy + 2 * pure - 2 * debt
            reserve = upper - 1196 - (808 - 2 * debt)
            if energy >= 146 and reserve >= 0:
                assert reserve <= 10
                assert upper - 1468 <= 4 * (40 + pure - gap - reserve - 51) + 3

    for degree in range(15):
        order67_charge = degree**2 + SEEDS[13][66-degree]
        assert order67_charge >= max(279, 11*degree + 185)
        order66_charge = degree**2 + SEEDS[13][65-degree]
        assert order66_charge >= max(4*degree + 240, 267, 9*degree + 195)

    order67 = []
    for debt in range(154, 219):
        pure = (4988 - 18 * debt) // 28
        payment = 846 - 2 * debt
        for gap in range(19):
            energy = debt - gap
            if energy < 154:
                continue
            upper = 1700 + energy + 2 * pure - 2 * debt
            for v in range(19):
                width = upper - v
                if width < 1148 + payment:
                    continue
                for inactive in (40, 41):
                    floor = 287
                    for _ in range(2):
                        bare = 10 * inactive + pure - gap - v - (width - 4 * floor - 288) // 4
                        floor = max(floor, (18693 + 11 * bare - 94 * inactive + 66) // 67)
                    order67.append(4 * floor + payment - width)

    rows = []
    for k in range(19):
        row = []
        for i in range(8 + 7 * (18 - k)):
            if k == 0:
                row.append(308 - 22 * min(6, 2 * i // 27))
            else:
                row.append(min(440 - 44 * s - 6 * b + rows[k - 1][(2*i+15-2*s-b)//2]
                               for s in range(min(6, 2*i//(27+k)) + 1)
                               for b in range(7 - s)))
        assert all(a >= b for a, b in zip(row, row[1:]))
        rows.append(row)
    assert lean_table_nested("GeneralHypothesisEquivalence67.lean", "coupled85Rows") == rows

    order66 = []
    for debt in range(162, 189):
        pure = (4988 - 18 * debt) // 28
        for terminal_energy in range(18, 33):
            for extra in range(14):
                energy = terminal_energy + 144 + 2 * extra
                gap = debt - energy
                if gap < 0:
                    continue
                width = 1700 + energy + 2 * pure - 2 * debt
                payment = 904 + terminal_energy - energy - 2 * allowance(14, 27, 18, gap)
                if width >= 1096 + payment:
                    assert gap <= 14
                    order66.append(9828 + 6*(400 + pure - gap) + rows[18][(gap + 1)//2]
                                   - 22 * extra - 11 * width)
    assert min(order67) == 1
    assert min(order66) > 0
    return len(order67), min(order67), len(order66), min(order66)


def lean_table_nested(relative_path, name):
    """Read a rectangular or ragged two-dimensional Lean Nat literal."""
    import ast

    source = (ROOT / relative_path).read_text(encoding="utf-8")
    start = source.index("[", source.index(":=", source.index(f"def {name} ")))
    end = source.index("\n\n", start)
    return ast.literal_eval(source[start:end])


# k, floor, baseline line, global line, inactive line, minimum margin, profiles.
ORDER85_HIGH27 = [
    (16, 299, (4, 263), (0, 292), (14, 161), 2484, 3008),
    (17, 287, (6, 235), (1, 273), (15, 139), 1898, 8520),
    (18, 274, (4, 240), (1, 261), (13, 153), 1320, 19450),
    (19, 259, (2, 243), (0, 255), (13, 143), 1073, 42359),
    (20, 248, (5, 209), (0, 244), (14, 122), 880, 42408),
    (21, 237, (5, 199), (0, 231), (14, 113), 402, 39677),
    (22, 226, (4, 196), (1, 215), (16, 82), 136, 34020),
    (23, 215, (3, 193), (0, 210), (14, 97), 102, 26334),
    (24, 204, (3, 183), (0, 200), (13, 100), 108, 18768),
    (25, 194, (4, 167), (0, 190), (12, 102), 6, 12810),
    (26, 184, (4, 158), (0, 180), (14, 73), 62, 8268),
    (27, 174, (2, 161), (0, 171), (13, 76), 268, 4950),
    (28, 166, (4, 142), (0, 162), (13, 70), 596, 2664),
    (29, 158, (3, 140), (0, 153), (12, 73), 842, 1218),
    (30, 148, (1, 142), (0, 146), (13, 57), 1336, 420),
    (31, 139, (1, 133), (0, 138), (12, 60), 1696, 78),
]


def order85_high27_certificate():
    """Replay the mixed lines and exact debt-gap potentials."""
    results = []
    for k, floor, baseline, global_line, inactive_line, expected, rows in ORDER85_HIGH27:
        m = 84-k
        a, u = global_line
        t, v = inactive_line
        weight = m-2*a
        loss_weight = 4*(t-a)
        assert 0 <= loss_weight <= weight
        for d in range(15):
            charge = d*d + SEEDS[13][m-d-1]
            assert all(s*d+b <= charge for s, b in (baseline, global_line, inactive_line))
        slope, intercept = baseline
        assert (m-2*slope)*(floor-1) < m*intercept

        @cache
        def potential(j, gap):
            if j == 0:
                return weight*(28-2*min(6, gap//27))
            return min(weight*(40-4*s)-loss_weight*w+potential(j-1, gap+14-2*s-w)
                       for s in range(min(6, gap//(27+j))+1) for w in range(7-s))

        @cache
        def allowance_at(gap):
            return allowance(14, 27, k, gap)

        base = 18+8*k
        count = 0
        smallest = None
        for inactive in range(27, 59-k):
            for debt in range(base, 6*(85-inactive)+1):
                pure = (4988-18*debt)//28
                if pure < 0:
                    continue
                upper = 1700+2*pure-debt
                for charge in range(base, debt+1):
                    gap = debt-charge
                    extra = charge-base
                    payment = 40*(k+1)-2*extra-2*allowance_at(gap)
                    if upper < 4*floor+payment:
                        continue
                    margin = (4*(m*u+(v-u)*inactive)+loss_weight*(10*inactive+pure)
                              + potential(k, gap)-(2*weight-loss_weight)*extra-weight*upper)
                    smallest = margin if smallest is None else min(smallest, margin)
                    count += 1
        assert (smallest, count) == (expected, rows), (k, smallest, count)
        compressed_count = 0
        compressed_minimum = None
        inactive_coefficient = 4*(v-u)+10*loss_weight
        for gap in range(349-base):
            for extra in range(14):
                debt = base+gap+extra
                pure = (4988-18*debt)//28
                upper = 1700+2*pure-debt
                max_inactive = min(58-k, (510-debt)//6)
                payment = 40*(k+1)-2*extra-2*allowance_at(gap)
                if max_inactive < 27 or pure < 0 or upper < 4*floor+payment:
                    continue
                inactive = 27 if inactive_coefficient >= 0 else max_inactive
                margin = (4*(m*u+(v-u)*inactive)+loss_weight*(10*inactive+pure)
                          + potential(k, gap)-(2*weight-loss_weight)*extra-weight*upper)
                compressed_minimum = margin if compressed_minimum is None else min(compressed_minimum, margin)
                compressed_count += 1
        assert compressed_minimum == expected
        results.append((k, smallest, count, compressed_count))
    return results


def main():
    closed_floors = [degree**2 + SEEDS[13][min(67, 72 - degree)] for degree in range(15)]
    assert supporting_line(73, closed_floors) == (372, 7, 300)
    assert all(value >= 7 * degree + 300 for degree, value in enumerate(closed_floors))
    print("Cap 14, order 73: verified the 15 supporting-line inequalities for 372 edges.")
    assert comparison_floor(13, 56, False) == 153
    assert comparison_floor(13, 56, True) == 195
    print("C   m   m-C   unseeded   seeded")
    for cap, order in [(13, 56), (14, 56), (14, 60), (14, 73), (15, 64), (15, 78), (16, 68), (18, 80)]:
        print(cap, order, order - cap, comparison_floor(cap, order, False),
              comparison_floor(cap, order, True))
    _, _, margins = band85()
    print("Order-85 cap-14 budget margins, by depth index k=0..15:", margins)
    print("Saturated order-85 rows, maximum reserve, minimum scaled bare margin:",
          saturated85_certificate())
    print("Order-85 high-41 compressed certificates:", order85_high41_certificate())
    print("Order-85 high-40 order-67 and order-66 rows and margins:",
          order85_high40_certificate())
    print("Order-85 high-27 depths, margins, original and compressed profiles:", order85_high27_certificate())
    print("Aggregate probes: U/3, guaranteed comparison plus payment, strict margin, slack needed")
    for profile in [(67, 13, 11, 98, 130, 20), (67, 13, 11, 102, 105, 30),
                    (75, 14, 11, 98, 130, 20)]:
        print(profile, width_probe(*profile))


if __name__ == "__main__":
    main()

