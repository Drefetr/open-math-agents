"""Small explicit K4-free controls for ExchangePrices.md."""
from protected_payment import edge, host, optimal, safe, subsets


def triangles(*items):
    return {edge(a, b) for a, b, c in items
            for a, b in ((a, b), (a, c), (b, c))}


def obstruction():
    # u is a tip on the first record and the extra common neighbour.
    for extra in [False, True]:
        edges = triangles("stu", "prw", "spu")
        if extra:
            edges |= triangles("stv", "prz")
        conflicts = host(edges)
        bank = set("turw" + ("vz" if extra else ""))
        assert safe(conflicts, bank) and safe(conflicts, set("sp"))
        assert len(optimal(conflicts, bank, set("sp"))[0]) == 2 + extra
        assert not safe(conflicts, (bank - set("tr")) | set("sp"))
        for owner, target in ("st", "pr"):
            assert safe(conflicts, (bank - {target}) | {owner})


def partner():
    for restored in (False, True):
        edges = triangles("stu", "stv", "stx", "tax")
        if restored:
            edges |= triangles("sxz")
        conflicts = host(edges)
        bank = set("tuvaz")
        after = (bank - {"t"}) | {"s"}
        assert safe(conflicts, bank) and safe(conflicts, after)
        assert {"t"} in optimal(conflicts, bank, {"x"})
        assert len(optimal(conflicts, after, {"x"})[0]) == int(restored)
        if restored:
            assert edge("t", "z") not in edges


def joint():
    # Each individual blocker graph is a two-edge path. Their union
    # is a square with a minimum cover {t,b} missed by singleton tests.
    conflicts = host(triangles("stu", "stv", "xta", "xab", "ytc", "ycb"))
    bank = set("tuvabc")
    after = (bank - {"t"}) | {"s"}
    for group in subsets("xy"):
        before = optimal(conflicts, bank, group)
        new = optimal(conflicts, after, group)
        if len(group) < 2:
            assert len(before[0]) == len(new[0]) == len(group)
            assert all(cover in new for cover in before)
            assert all("t" not in cover for cover in before)
        else:
            assert set("tb") in before and new == [{"b"}]


def adjacent():
    # A triangle at the omitted endpoint. Neither singleton pays anything.
    for tip in ("s", "t"):
        conflicts = host(triangles("stu", "stv", tip + "xy"))
        bank = set("tuv")
        after = set("suv")
        assert safe(conflicts, set("xy"))
        for x in "xy":
            assert optimal(conflicts, bank, {x}) == [set()]
            assert optimal(conflicts, after, {x}) == [set()]
        for side in [bank, after]:
            expected = {tip} if tip in side else set()
            assert optimal(conflicts, side, set("xy")) == [expected]


if __name__ == "__main__":
    obstruction()
    partner()
    joint()
    adjacent()
    print("OK: simultaneous obstruction, two-tip cost, active partner, joint discrepancy, adjacent pair")
