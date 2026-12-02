"""Necessary high-anchor multisets for order-nine sets retaining seven or eight spokes."""


def grades(*, high_purity=False, full_purity=False, c_limit=6):
    # Each tuple gives the bare degree, low bare degree, an upper bound on
    # the adjusted ordinary low degree, and a lower bound on adjusted cost.
    low_upper = {
        6: (7, 8, 9, 8, 9, 10, 6),
        7: (5, 6, 7, 8, 6, 7, 6),
        8: (2, 3, 4, 5, 4, 4),
    }
    cost_lower = {
        6: (0, 0, 0, 0, 0, 0, 2),
        7: (1, 1, 1, 1, 1, 1, 4),
        8: (3, 3, 3, 3, 3, 6),
    }
    for b in (6, 7, 8):
        for c, low in enumerate(low_upper[b][:c_limit + 1]):
            cost = cost_lower[b][c]
            if b == 8 and (full_purity or (high_purity and c >= 4)):
                low, cost = c - 1, 6
            yield b, c, low, cost


def rows(r=8, **bounds):
    options = tuple(grades(**bounds))
    for t in range(10):
        for s in range(min(6, 9 - t) + 1):
            if not r <= t + s <= 9:
                continue
            mins = (5 * t + r + 5, 7 * t + s - 23, 15 * t + s - 49)
            max_cost = 21 - r

            def fill(i, names, bare, spokes, low, cost):
                left = t - len(names)
                if cost > max_cost:
                    return
                if not left:
                    if bare >= mins[0] and spokes >= mins[1] and low >= mins[2]:
                        yield t, s, names, bare, low - mins[2], cost
                    return
                # All unused grades have b<=8,c<=6 and adjusted low<=10.
                if bare + 8 * left < mins[0] or spokes + 6 * left < mins[1]:
                    return
                if low + 10 * left < mins[2]:
                    return
                for j in range(i, len(options)):
                    b, c, ell, delta = options[j]
                    yield from fill(j, (*names, 10 * b + c), bare + b,
                                    spokes + c, low + ell, cost + delta)

            yield from fill(0, (), 0, 0, 0, 0)


def verify():
    preliminary = tuple(rows())
    assert len(preliminary) == 26
    high_append = tuple(row for row in preliminary if row[0] + row[1] == 9)
    assert high_append == (
        (5, 4, (65, 83, 83, 83, 83), 38, 0, 12),
        (5, 4, (73, 73, 83, 83, 84), 38, 0, 11),
        (5, 4, (73, 75, 83, 83, 83), 38, 0, 11),
    )

    impure_u = tuple(row for row in rows(high_purity=True) if row[:2] == (5, 3))
    assert impure_u == (
        (5, 3, (64, 83, 83, 83, 83), 38, 0, 12),
        (5, 3, (65, 82, 83, 83, 83), 38, 0, 12),
        (5, 3, (65, 83, 83, 83, 83), 38, 1, 12),
        (5, 3, (72, 75, 83, 83, 83), 38, 0, 11),
        (5, 3, (73, 73, 83, 83, 83), 38, 2, 11),
        (5, 3, (73, 74, 83, 83, 83), 38, 0, 11),
        (5, 3, (73, 75, 82, 83, 83), 38, 0, 11),
        (5, 3, (73, 75, 83, 83, 83), 38, 1, 11),
        (5, 3, (75, 75, 83, 83, 83), 38, 0, 11),
    )

    for name, census in (("initial", preliminary), ("high append", high_append),
                         ("impure (8,3)", impure_u)):
        print(f"{name}: {len(census)}")
        for row in census:
            print(*row)


def verify_pure_cases():
    last = (6, 2, (73, 73, 73, 73, 75, 85), 43, 0, 11)
    after_u = tuple(row for row in rows(high_purity=True) if 83 not in row[2])
    assert after_u == (last,)
    assert tuple(rows(full_purity=True)) == (last,)

    at_seven = tuple(rows(7, full_purity=True))
    assert len(at_seven) == 370
    assert max(s for _, s, _, _, _, _ in at_seven) == 3

    at_low_seven = tuple(rows(7, full_purity=True, c_limit=4))
    assert at_low_seven == (
        (6, 1, (64, 73, 73, 73, 73, 84), 42, 2, 10),
        (6, 1, (64, 73, 73, 73, 74, 84), 42, 0, 10),
        (6, 1, (73, 73, 73, 73, 74, 74), 42, 2, 6),
        (6, 1, (73, 73, 73, 74, 74, 74), 42, 0, 6),
    )
    print(f"Retained-eight after impure (8,3) exclusion: {len(after_u)}")
    print(f"Retained-eight with full purity: {len(tuple(rows(full_purity=True)))}")
    print(f"Retained-seven with full purity: {len(at_seven)}; at most three low spokes")
    print(f"Retained-seven with full purity and c <= 4: {len(at_low_seven)}")
    for row in at_low_seven:
        print(*row)


def verify_four_spoke_cap():
    high_append = tuple(row for row in rows(c_limit=4) if row[0] + row[1] == 9)
    assert high_append == ((5, 4, (73, 73, 83, 83, 84), 38, 0, 11),)
    low_append = tuple(row for row in rows(c_limit=4, high_purity=True)
                       if row[0] + row[1] == 8)
    assert low_append == (
        (5, 3, (64, 83, 83, 83, 83), 38, 0, 12),
        (5, 3, (73, 73, 83, 83, 83), 38, 2, 11),
        (5, 3, (73, 74, 83, 83, 83), 38, 0, 11),
    )
    assert not tuple(rows(c_limit=4, full_purity=True))
    print("Retained-eight with c <= 4: one high append, three low appends after high purity,"
          " and zero rows with full purity")


if __name__ == "__main__":
    verify()
    verify_pure_cases()
    verify_four_spoke_cap()
