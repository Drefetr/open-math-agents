"""Finite checks of Device.md.  Standard library, run with assertions enabled.

The large grid, probabilistic separation and all-k quantifiers are proved
on paper. This script works with the actual level formulas and with a
small projection model for the coordinate argument.
"""
from itertools import combinations, product

Q = 1009
PACKETS = range(1, 6)
E, O, BLANK = 0, 1, 2
TRIGGER = {(350, O), (360, E)}


def contacts(j):
    """Pairs (level, forbidden endpoint) on one local line."""
    return {((-j) % Q, O), (j, E)} | {
        (50 + 52*b + 8*a + j, O if j <= b + 1 else E)
        for b in range(4) for a in range(5)
    }


def min_holes(blocked):
    """Exact circular three-state DP, permitting no E followed by O."""
    valid = [[p for p in (E, O, BLANK) if (i, p) not in blocked]
             for i in range(Q)]
    answer = Q
    for first in valid[0]:
        dp = {first: int(first == BLANK)}
        for options in valid[1:]:
            dp = {cur: min((v + int(cur == BLANK)
                            for prev, v in dp.items()
                            if (prev, cur) != (E, O)), default=Q + 1)
                  for cur in options}
        answer = min(answer, min(v for last, v in dp.items()
                                 if (last, first) != (E, O)))
    return answer


def line_checks():
    w = {i % Q for i in range(-5, 6)} | set(range(51, 244))
    assert not w.intersection(range(350, 361))
    assert not w.intersection(range(395, 406))
    for j in PACKETS:
        adj = contacts(j)
        assert len(adj) == 22 and all(i in w for i, p in adj)
        for i, p in adj:
            if p == E:
                assert (i, O) not in adj and ((i + 1) % Q, O) not in adj
        for other in PACKETS:
            if other != j:
                assert not ({i for i, p in adj} &
                            {i for i, p in contacts(other)})
        cut = 50 + 52*(j-1)
        row = [BLANK] + [O if i < cut else E for i in range(1, Q)]
        assert all((p, row[(i+1) % Q]) != (E, O)
                   for i, p in enumerate(row))
        assert row.count(BLANK) == 1
        assert all(row[i] != p for i, p in adj)
        for other in PACKETS:  # pressure from another copy
            assert row[-other] != O and row[other] != E

    count = 0
    for n in range(6):
        for chosen in combinations(PACKETS, n):
            forbidden = set().union(*(contacts(j) for j in chosen))
            for both in (False, True):
                bad = forbidden | (TRIGGER if both else set())
                cost = min_holes(bad)
                assert cost >= (5 if n >= 2 else n) + int(both)
                if n <= 1:
                    assert cost == n + int(both)
                count += 1
    print("Local packets, full choices, circular loss tests", 5, 5, count)


def rival_checks():
    # Along the assigned line, the rival level increases by zero or one.
    for j, step in product(PACKETS, (0, 1)):
        states = {E, BLANK}  # The first O is forbidden.
        for i in range(-j, j + 1):
            assert 395 <= 400 + i*step <= 405
            if i == -j:
                continue
            # Propagate only histories with no holes.
            states = {p for p in (E, O) for prev in states if prev != BLANK
                      and (prev, p) != (E, O)}
        assert not states.intersection({O})  # Last E forbidden.
    print("External pressure intervals", 10)


def column_checks():
    # Tiny alphabet, all column patterns incl. repetitions and zero rows.
    # Enumerate multiplicities up to q, since larger ones can be truncated.
    checks = 0
    for q, k in ((2, 3), (3, 2), (5, 1)):
        types = list(product(range(q), repeat=k))
        d = (q - 1)*len(types) + 1
        for counts in product(range(q + 1), repeat=len(types)):
            if sum(counts) < d:
                continue
            assert max(counts) >= q
            column = types[counts.index(q)]
            assert all((q*x) % q == 0 for x in column)
            checks += 1
    print("Small coordinate multiplicity tests", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    line_checks()
    rival_checks()
    column_checks()
