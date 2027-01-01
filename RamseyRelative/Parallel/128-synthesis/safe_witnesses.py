"""Local controls for SafeWitnesses. No host enumeration."""
from protected_payment import host, price, safe, subsets
from exchange_prices import triangles


def whole_group():
    # z avoids the only private neighbour y. The remote edge uv defeats it.
    bad = host(triangles("abx", "axy", "bxz", "axp", "zuv", "puv"))
    W = set("xyuv")
    left, right = set("pza"), set("pzb")
    assert all(safe(bad, row) for row in (W, left, right))
    assert not any(set("zy") <= f for f in bad)
    for X in subsets(W):
        gap = price(bad, left, X) - price(bad, right, X)
        assert gap == int(X == W)


def loads():
    # Four ordered positions share active z. Split the contacts evenly.
    edges = triangles(("z", "u", "v"))
    for i in range(4):
        a, b, x, y = [(label, i) for label in "abxy"]
        end = "uv"[i % 2]
        edges.update(triangles((a, b, x), (a, x, y), (b, x, "z"),
                               ("z", b, end)))
    bad = host(edges)
    W = {"u", "v"} | {(label, i) for i in range(4) for label in "xy"}
    assert safe(bad, W)
    for i in range(4):
        b, x = ("b", i), ("x", i)
        contacts = {p for p in W if frozenset((b, p)) in edges}
        assert len(contacts & {"u", "v"}) == 1
        assert safe(bad, (W - contacts) | {x, "z"})
    assert all(sum(frozenset((("b", i), p)) in edges for i in range(4)) == 2
               for p in ("u", "v"))


def inactive():
    # Three inactive uses are possible. The fourth is excluded even if active.
    uses, forbidden, count = [], set(), 0
    for inactive_set in ({"z"}, set(), {"z"}, {"z"}, set()):
        uses.append("z" not in forbidden)
        count += int("z" in inactive_set)
        if count >= 3:
            forbidden.add("z")
    assert uses == [True, True, True, True, False]


if __name__ == "__main__":
    whole_group()
    loads()
    inactive()
    print("OK: four-point failure, split active contacts, inactive cutoff")
