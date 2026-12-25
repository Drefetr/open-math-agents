"""Exact replay for the active and inactive contact cuts.

Only Python integers and the standard library are used.  This checks finite
arithmetic implications of the accompanying graph proof.  It does not search
for capped counterexamples or treat arbitrary degree lists as graphs.
"""
from functools import lru_cache


@lru_cache(None)
def private_cap(j):
    if not j:
        return 0
    t = private_cap(j - 1) + j + 1
    return t - t * j % 2


@lru_cache(None)
def marked_column(j, sharp):
    if not sharp:
        return private_cap(j)
    # A marked anchor has a common neighbour with the root.  Neither
    # the root nor that neighbour belongs to its outsider repair group.
    return max(min(12 + z, 2 * z + private_cap(j - z)) for z in range(j + 1))


@lru_cache(None)
def allowance(d, b, sharp):
    return max(2 * (16 + (j != 1)) * t + 2 * b * j
               + (d - b) * marked_column(j, sharp)
               for t in range(15 - d) for j in (15 - d - t,))


def parameters(n, reduced, sharp):
    # Tuple entries after alpha are independent of the active count.
    # alpha=1 for an active vertex.  a and q count bare and marked
    # neighbours in the active set.  h and r count the inactive ones.
    for d in range((n + 12) // 14, 15):
        for m in range(d + 1):
            if 0 < m < (5 if reduced else 2):
                continue
            b = d - m
            delta = allowance(d, b, sharp)
            F = 4 * (n - 1 - d) - delta
            assert F >= 0
            for a in range(b + 1):
                h = b - a
                for q in range(m + 1):
                    r = m - q
                    for alpha in range(1 + int(q >= 8)):
                        D = alpha * (6 - b)
                        E = alpha * (q - 8)
                        price = 18 * D + 28 * (1 - alpha) * max(0, d - 10)
                        extra = (24 if reduced else 16) * alpha
                        cross = (2 if reduced else 1) * alpha * r
                        clip = max(0, 16 * a - delta) if not m else 0
                        KA = (2 * (b * (a + q) - a) + q * (m - 1)
                              - alpha * F - extra - cross - clip)
                        KI0 = 2 * a * (h + r) + q * r - cross - 2 * h * (a == 0)
                        yield (alpha, price, KA, KI0, h if alpha else -a,
                               r if alpha else -q, D, E, a, b, q, delta)


def maxima(rows, s, coef):
    k, x, y, l, w = coef
    assert k >= 0 and x >= 0 and y >= 0
    top = [None, None]
    for alpha, price, KA, KI0, bare, mark, _, _, a, b, q, delta in rows:
        KI = KI0 if alpha else KI0 - max(4 * (s - a - q) - delta, -2 * b)
        value = k * price + x * KA + y * KI + l * bare + w * mark
        if top[alpha] is None or value > top[alpha]:
            top[alpha] = value
    return top[1], top[0]


def upper(rows, n, i, coef):
    A, I = maxima(rows, n - i, coef)
    return (n - i) * A + i * I


def scalar_certificate(n, i):
    # Return (NoSigning plus rank, sharpened floor, integer dual).
    # A first component zero in the dual certifies impossibility.
    if i <= 35:
        return False, False, (0, 5, 2, 96, 96)
    if i <= 39:
        return False, False, (2, 7, 3, 173, 149)
    if i <= 46:
        return False, False, (4, 5, 4, 176, 109)
    if i <= 48:
        return False, False, (8, 14, 11, 432, 288)
    if i <= 50:
        return False, True, (23, 27, 30, 959, 518)
    if i <= 58:
        return True, True, (2, 2, 2, 69, 36)
    return True, True, (1, 1, 1, 42, 24)


def all_active(n):
    # Unmodified clipped floor.  Neither the rank argument nor NoSigning.
    return max(2 * (d - m) * (d - 1) + m * (m - 1) - 16
               - (4 * (n - 1 - d) - allowance(d, d - m, False))
               for d in range(8, 15) for m in range(8, d + 1))


def row_checks(rows, n):
    u = n - 85
    for alpha, _, KA, _, bare, mark, D, E, _, _, _, _ in rows:
        first = KA + 23 * bare + 22 * mark
        rhs = 14 - 4 * u if alpha else 3
        assert 3 * first + 29 * D + 10 * E <= 3 * rhs
        second = KA + 26 * bare + 22 * mark
        assert second <= ((32 - 4 * u) if alpha else 0)


def first_uncovered_profile():
    # Multiplicity, active, degree, marked degree, bare to A, marked to A.
    # These integers witness a limitation of the two cuts. In fact the one
    # nonpure inactive vertex makes the full triangle distribution impossible.
    hist = [
        (1, 1, 12, 9, 0, 8), (45, 0, 13, 0, 3, 0),
        (2, 0, 13, 0, 4, 0), (2, 1, 13, 8, 0, 8),
        (3, 1, 13, 9, 0, 8), (3, 0, 14, 0, 2, 0),
        (2, 0, 14, 0, 3, 0), (16, 1, 14, 8, 1, 8),
        (10, 1, 14, 9, 0, 8), (1, 0, 14, 14, 0, 14),
    ]
    rows = list(parameters(85, True, True))
    totals = [0] * 9
    for count, A, d, m, a, q in hist:
        b = d - m
        delta = allowance(d, b, True)
        row, = (row for row in rows if row[0] == A and row[-4:] == (a, b, q, delta))
        _, price, ka, ki0, bare, mark, D, E, *_ = row
        ki = ki0 - (1 - A) * max(4 * (32 - a - q) - delta, -2 * b)
        for k, x in enumerate([1, A, bare, mark, ka, ki, D, E, price]):
            totals[k] += count * x
    assert totals == [85, 32, 0, 0, 0, 0, 21, 0, 4998]
    print("Arithmetic profile n=85 I=53, KA=KI=0, D=21 E=0 X=165, price=4998.")


def check():
    assert [marked_column(j, True) for j in range(1, 10)] == [2, 5, 8, 12, 13, 14, 16, 17, 19]
    checked = 0
    print("n  old/all  through I  type       scaled reserve")
    for n in range(85, 98):
        rows = {(red, sharp): list(parameters(n, red, sharp))
                for red, sharp in [(False, False), (False, True), (True, True)]}
        old = all_active(n)
        assert old == -8 - 4 * (n - 85)
        row_checks(rows[True, True], n)
        # Signed and unsigned proofs cover the stated prefixes uniformly.
        limit = 52 + 2 * (min(n, 90) - 85)
        reserve = None
        for i in range(limit + 1):
            red, sharp, co = scalar_certificate(n, i)
            key = rows[red, sharp]
            cap = co[0] * (n + 1) * (n - 27)
            reserve = cap - upper(key, n, i, co)
            assert reserve >= 0 and (co[0] or reserve > 0), (n, i, co, reserve)
            checked += len(key)
        if n <= 90:
            print(f"{n:2d} {old:7d} {limit:10d}  scalar     {reserve:7d}")
        else:
            # These stronger results exclude all indicated active counts
            # without a witness order or a positive witness excess input.
            i = {91: 70, 92: 75, 93: 79}.get(n, n - 1)
            co = ((0, 21, 1, 519, 451) if n == 91 else
                  (0, 1, 0, 23, 22) if n <= 93 else (0, 1, 0, 26, 22))
            for j in range(i + 1):
                cost = upper(rows[True, True], n, j, co)
                assert cost < 0, (n, j, co, cost)
                checked += len(rows[True, True])
            print(f"{n:2d} {old:7d} {i:10d}  impossible {-cost:7d}")
    print(f"{checked} dual row evaluations passed")
    first_uncovered_profile()
    # A nearby row class still passes this relaxation.  This is only
    # arithmetic, and does not claim the existence of any such graph.
    n, i = 85, 53
    co = scalar_certificate(n, i)[2]
    over = upper(list(parameters(n, True, True)), n, i, co) - co[0] * 4988
    assert over > 0
    print(f"At n=85 I=53 this chosen dual overshoots by {over}/{co[0]}.")


if __name__ == "__main__":
    check()
