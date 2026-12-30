"""Recheck both fifteen-site profiles of Bare.md. Run python3 -B bare.py."""

from functools import lru_cache
from itertools import combinations


GUARD = (
    (10770, 17697, 6472, 26244, 16833, 706, 9268, 6200,
     8214, 4137, 4170, 16517, 1668, 329, 2074),
    (192, 52, 3840, 28672, 9),  # A, B, H, Q, A2
    ((6, 5, 5, 4), (4, 4, 4, 3), (4, 4, 4, 4), (3, 3, 3, 2),
     (6, 5, 5, 4), (4, 4, 3, 3), (4, 4, 4, 4), (3, 3, 3, 1)),
)
OPPOSITE = (
    (10770, 17697, 2376, 18052, 4545, 8898, 17460, 2104,
     22, 4137, 12362, 20613, 3600, 1057, 2122),
    (22, 193, 3840, 28672, 28928),  # A, B, H0, Q, p
    ((5, 5, 5, 4), (5, 4, 4, 3), (4, 4, 4, 4), (3, 3, 3, 2),
     (4, 3, 4, 3), (3, 3, 3, 2), (4, 3, 4, 3), (3, 3, 3, 2)),
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify(name, data, intersections):
    rows, groups, table = data
    check(len(rows) == 15 and len(groups) == 5, "wrong dimensions")
    full = (1 << 15) - 1
    for i, row in enumerate(rows):
        check(0 <= row <= full and not row & (1 << i), f"invalid row {i}")

    edges = []
    for i, j in combinations(range(15), 2):
        check((rows[i] >> j & 1) == (rows[j] >> i & 1), f"asymmetry at {i},{j}")
        if rows[i] >> j & 1:
            edges.append((1 << i) | (1 << j))
            check(not rows[i] & rows[j], f"triangle on edge {i},{j}")

    for g in groups:
        check(0 < g <= full and all(g & e != e for e in edges), "bad site group")
    for i, j in combinations(range(5), 2):
        check(groups[i] & groups[j] == intersections.get((i, j), 0),
              f"unexpected intersection {i},{j}")

    independent = [
        m for m in range(full + 1)
        if all(m & e != e for e in edges)
    ]

    @lru_cache(None)
    def alpha(m):
        if not m:
            return 0
        i = m.bit_length() - 1
        rest = m ^ (1 << i)
        return max(alpha(rest), 1 + alpha(rest & ~rows[i]))

    for hit in range(32):
        blocked = 0
        for i, group in enumerate(groups):
            if hit >> i & 1:
                blocked |= group
        exact = max(m.bit_count() for m in independent if not m & blocked)
        check(alpha(full ^ blocked) == exact == table[hit >> 2][hit & 3],
              f"profile mismatch at {name} mask {hit}")
    print(name, "edges", len(edges), "independent sets", len(independent),
          "hit masks", 32)
    for i, row in enumerate(table):
        print(i, *row)


if __name__ == "__main__":
    verify("guard", GUARD, {})
    verify("opposite", OPPOSITE, {(2, 4): 1 << 8, (3, 4): 28672})
