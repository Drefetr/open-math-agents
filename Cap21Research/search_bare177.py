"""Exact bare crossing replay at (94,35,-20).

The existing 34 full-domain assignments attain X = 0. Check the two
independent formulas on each one, and the two alternatives to Whole177.
No optimization or denominator cut-off is used in the classification.
"""
from collections import Counter
import re

from live177 import archived
from search_eight177 import (FLAGS, GRID, ROOTS, SOURCE, light, margins, mass,
                             matrix, minimum, passed, read_blocks, replay, support, validate)

POINTS = {(2, 2), (2, 3), (3, 3), (3, 4), (4, 4)}


def crossing(rows):
    deleted = lost = 0
    for n, role, (m, b, a, q, e, B, i, j), (loss, v, link, extra) in rows:
        if role in ("pre", "last"):
            deleted += n*(2*B-b-(b-a))
        elif role == "stay":
            assert 0 <= loss <= a
            lost += n*loss
    assert deleted == lost
    return deleted


def histogram(rows):
    pairs = Counter()
    for n, role, d, _ in rows:
        if role == "stay":
            pairs[d[6], d[7]] += n
    return pairs


def fixed(rows):
    return [(n, r, d, u) for n, r, d, u in rows if u[1] or r in ("last", "idle")]


def examples():
    old = archived("EightRepair177", "Whole177")
    dry = archived("BareRepair177", "Dry177")
    one = archived("BareOne177", "Single177")
    src = (SOURCE/"BareOne177.lean").read_text()
    den = int(re.search(r"def singleDen177 : ℤ := (\d+)", src).group(1))
    assert histogram(dry) == histogram(old)
    assert fixed(dry) == fixed(old)
    assert mass(dry) == mass(old) == {ROOTS["0"]: 64}
    assert [(n, u[0]) for n, _, _, u in one if u[0]] == [(den, 1)]
    for rows, d, x in [(old, 64, 15), (dry, 64, 0), (one, den, den)]:
        assert crossing(rows) == x
        assert light(rows) == 37*d and support(rows) == (d, 0, 0)
        assert mass(rows)[ROOTS["0"]] >= d
        assert all(3*(a[3]-8)+2*a[1]-26 <= 10 for _, r, a, _ in rows if r != "idle")
        points = {p for p in passed(rows, d, GRID) if all(min(t) >= 0 for t in margins(rows, d, p))}
        assert POINTS <= points
        for p in POINTS:
            validate(rows, d, p, "10", True)
    print("Whole177 rejected at X = 15/64. Dry177 and Single177 attain X = 0 and 1 on all five pairs.")
    print("Dry177 preserves the full ordered pair histogram, live entries and inactive and last rows.")


def verify():
    # Recheck membership, first hosts and all previous linear constraints
    # on the complete matrix before checking integers on these same rows.
    replay(matrix())
    found = set()
    for code, h, points, den, rows in read_blocks():
        assert den > 0 and crossing(rows) == 0
        assert all(u[0] == 0 for _, _, _, u in rows)
        for p in points:
            assert h == minimum(code, p) and (code, p) not in found
            found.add((code, p))
    counts = Counter(code for code, p in found)
    assert [counts[c] for c in FLAGS] == [10, 10, 51, 51]
    assert len(found) == 122 and len({p for _, p in found}) == 52
    print("177 integral X, 122/122 branches, 52 pairs. Simultaneous minimum H and X = 0 throughout.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    examples()
    verify()
