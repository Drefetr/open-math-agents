"""Replay the labelled links in Weak.md using only the standard library."""
from itertools import combinations, product


def pairs(points):
    return {frozenset(p) for p in combinations(points, 2)}


def label(points):
    return "".join(sorted(points))


def main():
    vertices = "012345"
    rim = set(map(frozenset, ("01", "12", "23", "34", "40")))
    thick = rim | {frozenset("05")}
    full = thick | {frozenset("25")}
    single = {}
    for kept in combinations(vertices, 4):
        required = pairs(kept) & thick
        if len(required) == 1:
            single[label(kept)] = label(next(iter(required)))
    assert single == {"1245": "12", "1345": "34"}
    assert not pairs("135") & thick
    assert pairs("12345") & thick == set(map(frozenset, ("12", "23", "34")))
    print("four retained: " + ", ".join(f"{k} -> {v}" for k, v in single.items()))

    for tip, expected in (("2", {"4"}), ("0", {"3"})):
        allowed = {i for i in vertices if i not in ("5", tip)
                   and not (pairs((i, "5", tip)) & (full - {frozenset(("5", tip))}))}
        assert allowed == expected
    print("third vertex: possible link remainders for 2 and 0 are 4 and 3")

    diagonals = pairs("01234") - rim
    cases = 0
    for left, right in product(diagonals, repeat=2):
        if not left.isdisjoint(right):
            continue
        # These pairs are the path endpoints. Their members have opposite colours.
        cells = {frozenset((a, b)) for a, b in product(left, right)}
        assert len(cells) == 4 and len(cells & rim) == 3
        cases += 1
    assert cases == 10
    print(f"two endpoints: {cases} ordered disjoint pentagon pairs, 3 crossing cells each")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main()
