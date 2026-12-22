"""Screen nonbare ordinary extras at grade nine with T and R absent."""

from collections import Counter

D, E, Q, X, F = (9, 4), (9, 3), (8, 6), (8, 5), (7, 6)


def high_types():
    for b in range(6, 10):
        max_low = 4 if b == 9 else 6
        for c in range(max_low + 1):
            h = b - c
            if (b, c) == D:
                cost, ell = 5, 3
            elif (b, c) == E:
                cost, ell = 2, 3
            elif b == 9:
                cost, ell = 2, c + 2
            elif (b, c) == Q:
                cost, ell = 6, 5
            elif (b, c) == X:
                cost, ell = 3, 5
            elif b == 8:
                cost, ell = 0, min(13 - h, c + (2 if c >= 4 else 5))
            elif b == 7:
                cost, ell = int(c == 6), min(13 - h, c + (2 if c >= 5 else 5))
            else:
                cost, ell = 0, min(13 - h, c + 5) if c >= 5 else 13 - h
            yield b, c, h, 6 - c, cost, ell


def check(c, extra=None):
    low_extra = extra is None
    t = 9 - c if low_extra else 10 - c
    budget_deficit = 6 if low_extra else 5
    min_bare = 20 + 5 * t
    min_adjusted_low = 14 * t - 54
    old_types = sorted(
        (row for row in high_types() if row[2] > 0),
        key=lambda row: (row[3], -row[0], row[1]),
    )

    def visit(start, left, b, deficit, high_degree, cost, low_degree, selected):
        if (
            b + 9 * left < min_bare
            or deficit > budget_deficit
            or cost > 28
            or low_degree + 11 * left < min_adjusted_low
        ):
            return
        if left == 0:
            # The 9-c old spokes each send one high edge to the mark.
            crossings = high_degree - (9 - c)
            capacity = 2 * (13 - t)
            excess = max(0, crossings - capacity)
            shortage = max(0, capacity - crossings)
            if b >= min_bare + excess and cost + excess <= 28 and deficit + shortage <= budget_deficit:
                yield tuple(row[:2] for row in selected)
            return
        for i in range(start, len(old_types)):
            row = old_types[i]
            bare, _, high, loss, ordinary, adjusted = row
            if deficit + loss * left > budget_deficit:
                break
            yield from visit(
                i, left - 1, b + bare, deficit + loss, high_degree + high,
                cost + ordinary, low_degree + adjusted, [*selected, row],
            )

    if low_extra:
        yield from visit(0, t, 0, 0, 0, 0, 0, [])
        return
    if extra in (D, Q):
        return
    fixed = next(row for row in high_types() if row[:2] == extra)
    b, _, h, deficit, cost, adjusted = fixed
    yield from visit(0, t - 1, b, deficit, h, cost, adjusted, [fixed])


if __name__ == "__main__":
    expected = [
        Counter({F: 7, (8, 3): 2}),
        Counter({Q: 2, F: 4, (8, 3): 2}),
        Counter({Q: 4, F: 1, (8, 3): 2}),
    ]
    for c, profile in enumerate(expected):
        rows = list(check(c))
        assert len(rows) == 1 and Counter(rows[0]) == profile
        print("low extra", c, rows[0])
    for c in range(4):
        assert not any(next(check(c, row[:2]), None) for row in high_types())
        print("high extra", c, 0)
