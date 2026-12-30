"""Independent verification of the two site tables. Run without -O."""

from itertools import combinations

TABLES = {
    "12": (
        "03 08 09 0C 0E 0F 14 18 1A 1D 26 29 2A 2B 2E 2F 36 3A "
        "3B 3D 49 4B 4C 4E 4F 58 5A 5C 5D 5E 5F 68 6C 79 7A 7B 7C 8B 9D"
    ),
    "123": (
        "03 08 09 0B 0E 0F 14 18 1A 1D 1F 26 29 2A 2C 2E 2F 36 "
        "3A 3C 3D 49 4B 4C 4E 58 5B 5C 5D 5E 5F 68 6B 78 7A 7C 7D 7E 9D AB"
    ),
}
ROWS = "11122233AAAUuVvw"


def check(v_contacts, raw):
    edges = {tuple(int(c, 16) for c in x) for x in raw.split()}
    assert all(i < j for i, j in edges)
    for i, j, k in combinations(range(16), 3):
        assert not {(i, j), (j, k), (i, k)} <= edges
    # Allowed disjointness relations, in site order.
    allowed = {("1", "2"), ("1", "3"), ("2", "3"), ("A", "U"), ("A", "V")}
    for row, contacts in [("A", "123"), ("U", "123"), ("u", "123"),
                          ("V", v_contacts), ("v", v_contacts), ("w", "12")]:
        allowed.update((p, row) for p in contacts)
    assert all((ROWS[i], ROWS[j]) in allowed for i, j in edges)

    hist = [0] * 17
    for mask in range(1 << 16):
        if any((mask >> i) & (mask >> j) & 1 for i, j in edges):
            continue
        t = {row for i, row in enumerate(ROWS) if mask >> i & 1}
        size = mask.bit_count()
        hist[size] += 1
        a = int("A" in t)
        u = int("u" in t or a and "U" in t)
        v = int("v" in t or a and "V" in t)
        p = len(t & set("123"))
        z = max(a + u + v, int("3" in t) + v * (v_contacts == "12"))
        if "w" in t:
            assert size <= 3 + z, mask
        else:
            assert size <= 2 + max(p, z), mask
    assert not any(hist[7:])
    print(v_contacts, hist[:7])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for key, table in TABLES.items():
        check(key, table)
