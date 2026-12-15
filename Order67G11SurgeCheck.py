"""Replay the arithmetic of the H=25 initial (16 ≤ E ≤ 51) boxes and deletion rules.

The banks are proved from the last deletion back to the first. A reference
uses a one-based index into the next bank. Zero requires an empty child.
The graph lemmas supplying the legal states and payments are separate.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


from Order67G11TideCheck import (TRIANGLE, naturals, check_ranges, narrow_start,
                                 population, ceil, cut, plan)

FIRST = (21,42,16,51,16,210,3,42)


def guide(box, tree, bank, stats):
    s = narrow_start(box)
    t, T, e, E, d, D, u, U = s
    assert type(tree) is list
    if not tree:
        assert t > T or e > E or d > D or u > U
        stats["empty starts"] += 1
        return 0
    if len(tree) == 1:
        # Every band met by this box must be paid, including both
        # sides of a cut when the box straddles a boundary.
        rows = []
        if e <= 27:
            rows.append((100, 42*(t+e)+55*e+48*u+82*d, 131604))
        if E >= 28 and e <= 49:
            rows.append((100, 62*(t+e)+90*e+83*u+63*d, 134020))
        if E >= 50:
            rows.append((30, 20*(t+e)+36*e+17*u+22*d, 40826))
        v = max(ceil(rhs-rest, weight) for weight, rest, rhs in rows)
        assert all(weight*v+rest >= rhs for weight, rest, rhs in rows)
        stats["starts"] += 1
        plan((0, t, T, 8, E, U, D, v), tree[0], bank, stats)
        return population(s)
    j, k, left, right = tree
    assert type(j) is int and 0 <= j <= 3
    low, high = cut(s, 2*j, k)
    return guide(low, left, bank, stats)+guide(high, right, bank, stats)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    path = Path(__file__).with_name("Order67G11Surge.json")
    raw = path.read_bytes()
    data = json.loads(raw)
    assert set(data) == {"start", "banks"}
    banks = data["banks"]
    assert type(banks) is list and 0 < len(banks) < len(TRIANGLE)
    print(path.name, sha256(raw).hexdigest())
    check_ranges()
    stats = Counter()
    bank = []
    for i in range(len(banks), 0, -1):
        entries = banks[i-1]
        assert type(entries) is list and 0 < len(entries) < 1048576
        current = []
        for fields, tree in entries:
            p = naturals(fields, 8)
            assert p[0] == i
            plan(p, tree, bank, stats)
            current.append(p)
        bank = current
        print("Bank", i, "verified cells", len(bank))
    covered = guide(FIRST, data["start"], bank, stats)
    assert covered == population(FIRST) == population((0, 42, 16, 51, 0, 335, 0, 67))
    print("Initial states", covered, "paid boxes", stats["starts"], "empty boxes", stats["empty starts"])
    print("Rules r=0,1,2", [stats[r] for r in range(3)], "required (q,y) pairs", stats["required"])
    print("Rules using the adjusted shortfall", stats["adjusted"])
    print("Plan splits", stats["splits"], "empty plans", stats["empty plans"])
    print("Terminal payments", stats["terminal"], "triangle floors", TRIANGLE[:len(banks)+1])
    print("Child references", stats["hits"], "empty children", stats["empty children"])


if __name__ == "__main__":
    main()
