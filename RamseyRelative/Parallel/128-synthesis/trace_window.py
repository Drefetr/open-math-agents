"""Finite part of TraceWindow.md. Pure Python 3.10+, no solver or Git needed."""
from itertools import combinations

BASE = {
    "123": """03 08 09 0B 0E 14 18 1A 1D 26 29 2A 2C 2E 36
              3A 3C 3D 49 4B 4C 4E 58 5B 5C 5D 5E 68 6B 78 7A 7C 7D 7E 9D AB""",
    "12": """03 08 09 0C 0E 14 18 1A 1D 26 29 2A 2B 2E 36 3A
             3B 3D 49 4B 4C 4E 58 5A 5C 5D 5E 68 6C 79 7A 7B 7C 8B 9D""",
}
NAMES = "11122233aaaUuVv"


def bits(s):
    return sum(1 << int(c, 16) for c in s)


def check(table, split=False):
    # Each copy uses one of the last four contact patterns, with no copy edges.
    spokes = ({"12": "0125", "123": "01257", "13": "0127", "23": "4567"}
              if table == "123" else {"12": "0245", "123": "04567"})
    edges = [bits(pair) for pair in BASE[table].split()]
    assert all(e.bit_count() == 2 for e in edges)
    for trio in combinations(range(15), 3):
        mask = sum(1 << i for i in trio)
        assert sum(mask & e == e for e in edges) < 3
    for contact, sites in spokes.items():
        assert not any(bits(sites) & e == e for e in edges)
        assert all(NAMES[int(i, 16)] in contact for i in sites)
    for pair in BASE[table].split():
        i, j = (int(c, 16) for c in pair)
        x, y = NAMES[i], NAMES[j]
        if x in "123":
            if y in "123":
                assert x != y
            else:
                assert x in (table if y.lower() == "v" else "123")
        else:
            assert pair in ({"AB", "9D"} if table == "123" else {"8B", "9D"})

    # Possible old-point incidences on a,u,v. For the split, some av-only
    # points move from site 9 to D. Points not meeting these rows do not matter.
    points = []
    for old in range(1, 8):
        a, u, v = (bool(old & (1 << k)) for k in range(3))
        for moved in range(1 + int(split and old == 5)):
            sites = [a, a and not moved, a, u and not a, u,
                     v and (not a or moved), v]
            hit = sum(1 << i for i, flag in enumerate(sites, 8) if flag)
            assert not any(hit & e == e for e in edges)
            points.append((old, hit))

    failures = set()
    count = 0
    for mask in range(1 << 15):
        if any(mask & e == e for e in edges):
            continue
        count += 1
        # All old-point types still possible can be charged simultaneously.
        touched = 0
        for old, hit in points:
            if not hit & mask:
                touched |= old
        available = 7 ^ touched
        digits = {NAMES[i] for i in range(8) if mask >> i & 1}
        for n in range(len(spokes) + 1):
            for present in combinations(spokes, n):
                if any(mask & bits(spokes[t]) for t in present):
                    continue
                # Restore every selected copy, then as many compatible
                # distinguished vertices as possible. With no copies this
                # includes the option of restoring all the available digits.
                best = 0
                for r in range(len(digits) + 1):
                    for part in combinations(digits, r):
                        if any(set(part).intersection(t) for t in present):
                            continue
                        score = r + sum(bool(available >> i & 1) and
                                        not set(part).intersection(t)
                                        for i, t in enumerate(("123", "123", table)))
                        best = max(best, score)
                gap = mask.bit_count() - 2 - best
                if gap > 0:
                    assert gap == 1
                    failures.add((present, f"{mask:04X}", available, best))
    print(table, "split" if split else "full", count, "independent base sets")
    for row in sorted(failures):
        print(*row)
    return failures


def main():
    simple = {(("123",), "000E", 0, 0), (("123",), "100E", 2, 1)}
    assert check("12") == simple
    main_cases = {(t, "2050", 0, 0) for t in [
        ("123",), ("12", "123"), ("123", "13"), ("12", "13"), ("12", "123", "13")
    ]}
    general = main_cases | {
        (("13",), "0470", 1, 1), (("13",), "0660", 1, 1),
        (("23",), "080E", 0, 1), (("23",), "480A", 4, 1),
    }
    assert check("123") == general
    split = check("123", True)
    assert {f for f in split if set(f[0]) <= {"12", "123"}} == {
        ((), "1A02", 2, 1), (("12",), "0A88", 2, 1), (("123",), "2050", 0, 0),
        (("12", "123"), "2050", 0, 0),
    }
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
