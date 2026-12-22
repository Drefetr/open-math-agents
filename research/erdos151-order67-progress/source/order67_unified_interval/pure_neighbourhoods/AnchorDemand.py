"""Integer replay for AnchorDemand.md. Python 3.9+, standard library only."""


def choose2(n):
    return n * (n - 1) // 2


def mm_limit(m):
    return 2 if m == 2 else choose2(m)


def balanced_square(n, total):
    if n == 0:
        assert total == 0
        return 0
    a, b = divmod(total, n)
    return (n - b) * a**2 + b * (a + 1)**2


def local(p, m, g, d, o):
    # One term per occupied position. The missing-pair cost A is paid
    # locally before optimising, so it also reduces the degree budget.
    A = max(0, g - mm_limit(m - o) - o * (m - o))
    # At (k,p)=(13,8) average two upper bounds on skipped paths.
    mix = 40 if (p, m) == (8, 5) else 0
    return min((
        100 * (d * (d - 1) + 2 * q + 4 * t + 2 * A
               - o * (q - d) + (2 * o - m) * d)
        - (100 - mix) * d * t * (q - d) - 2 * mix * t * (d**2 // 4)
        + (20 if mix else 19) * (4 * q**2 - 4 * t * (q**2 // 4) - 2 * p * q)
        for q in range(d, p) for t in (0, 1) if q + 2 * t + A <= 12
    ), default=None)


def prices(p, m, g):
    rows = []
    for d in range(p):
        for o in range(m + 1):
            cost = local(p, m, g, d, o)
            if cost is not None:
                rows.append((d, o, cost))
    tab = {(0, 0): 0}
    for _ in range(p):
        new = {}
        for (D, O), value in tab.items():
            for d, o, add in rows:
                k = D + d, O + o
                cost = value + add
                if k not in new or cost < new[k]:
                    new[k] = cost
        tab = new
    return tab


def cases(k):
    for p in range(k + 1):
        m = k - p
        for g in range(mm_limit(m) + 1):
            for (twice_e, f), cost in prices(p, m, g).items():
                if twice_e % 2 or 3 * twice_e > 2 * p * p:
                    continue
                if f + 2 * g > k * m:
                    continue
                if cost + 100 * (balanced_square(m, f) - f) <= 2400 * p:
                    yield p, twice_e // 2 + f + g


def bounds(k, rows):
    # U = outsiders avoiding the other 13-k positions. The bounds hold
    # for any subfamily of U, with n its size and C its clipped contact count.
    nmax = max(min((k * k + p) // 2, (k * k + 2 * p + D) // 3)
               for p, D in rows)

    def floor(n):
        return min(max(2 * n - p, 3 * n - 2 * p - D)
                   for p, D in rows if p + D <= n)

    return min(54, nmax), floor


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")

    caps = (0, 1, 3, 6, 9, 14, 20, 25, 32, 39, 48, 54, 54, 54)
    maxima = (78, 71, 66, 61, 57, 53, 50, 48, 44, 42, 39, 37, 35, 33)
    print("k  |U| upper  distinct bare neighbours of L (lower)")
    for k in range(1, 14):
        rows = set(cases(k))
        cap, floor = bounds(k, rows)
        assert cap == caps[k]
        print(f"{k:2} {cap:8} {54 - cap:12}")
        ell = 13 - k
        if ell <= 4:
            vals = [floor(53 - t) + 2 * t - 98 for t in range(4 * ell + 1)]
            print("   lower bonuses before subtracting private users", vals)
            assert min(vals) == (1, 2, 4, 7, 8)[ell]
            for t, value in enumerate(vals):
                waste = 4*ell - t
                correction = (0, (waste+1)//2, (waste+1)//2,
                              max(0, waste-3), waste)[ell]
                assert value >= (1, 2, 4, 7, 8)[ell] + correction
            if ell == 4:
                assert vals == [24 - t for t in range(17)]
        if k == 13:
            got = tuple(max(D for P, D in rows if P == p) for p in range(14))
            print("   upper bounds on double users by private count", got)
            assert got == maxima
            assert floor(53) == 99
            for p, D in rows:
                if p + D > 53:
                    continue
                C = 159 - 2 * p - D
                assert 5 * (C - 99) >= 53 - p - D - 2
                if C <= 99:
                    assert (p, D) in {(7, 46), (8, 44), (9, 42)}
    print("OK")


if __name__ == "__main__":
    main()
