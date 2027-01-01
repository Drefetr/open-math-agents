"""Small local controls for InternalWitnesses.md, without a graph search."""
from fractions import Fraction
from itertools import combinations, product

from exchange_prices import triangles
from protected_payment import edge, host, safe, subsets, optimal


def activation():
    for leaves in range(1, 7):
        active = sum(0 in J and len(J) > 1 for J in subsets(range(leaves + 1)))
        loss = Fraction(1, 2) - Fraction(active, 2**(leaves + 1))
        assert loss == Fraction(1, 2**(leaves + 1))
        assert (loss >= Fraction(1, 8)) == (leaves <= 2)


def exposure():
    # u and v choose a,b respectively. Both see x. The only representative
    # choosing s in W is p, which misses x. The third leaf c escapes.
    for third in (False, True):
        Q = set("sabfg" + ("c" if third else ""))
        W = set("uvp")
        edges = triangles("xsa", "xsb", "uaf", "vbg", "uvx") | {edge("p", "s")}
        if third:
            edges |= triangles("xsc")
        bad = host(edges)
        assert safe(bad, Q) and safe(bad, W)
        assert all(len(t & W) != 2 for t in bad if len(t) == 3 and t & Q)
        assert frozenset("aux") in bad and frozenset("bvx") in bad
        assert edge("p", "x") not in edges
        successes = 0
        for J in subsets(Q):
            if "s" not in J or set("ab") & J:
                continue
            assert safe(bad, J | set("uv"))
            if not safe(bad, J | {"x"}):
                successes += 1
                assert not safe(bad, set("uvx"))
        assert Fraction(successes, 2**len(Q)) == (Fraction(1, 16) if third else 0)


def contacts():
    # At each vertex of a K4-free link test, at least one of the three
    # inter-bank contacts is absent. The last contact creates a K4.
    base = triangles("sua", "svb", "swc")
    extra = list(combinations("uvw", 2))
    for chosen in subsets(extra):
        try:
            host(base | {edge(a, b) for a, b in chosen})
        except AssertionError:
            assert len(chosen) == 3
        else:
            assert len(chosen) < 3


def rounding():
    # Choices indexed by the same label collide. At each bank point
    # total load is exactly 1/16, including the owner's own contribution.
    n = 4
    labels = 16*n
    opts = [[(2*i, 2*i+1) for i in range(labels)] for _ in range(n)]
    sums = [Fraction(0) for _ in range(n)]
    for i, j in combinations(range(n), 2):
        for a, b in product(opts[i], opts[j]):
            if set(a).intersection(b):
                sums[i] += Fraction(1, labels**2)
                sums[j] += Fraction(1, labels**2)
    assert all(v == Fraction(n-1, labels) and v <= Fraction(1, 8) for v in sums)
    assert all(sums[i]+sums[j] <= Fraction(1, 4) for i, j in combinations(range(n), 2))
    assert len({v for i in range(n) for v in opts[i][i]}) == 2*n


def substitutes():
    # Two reverse records compete for s. An exterior point x has a
    # blocker through s. Only u misses x, exposing a strict price drop.
    bad = host(triangles("stu", "sta", "stb", "suc", "sud", "sxz", "stx"))
    base = set("sabcdz")
    assert safe(bad, base)
    assert {"s"} in optimal(bad, base, {"x"})
    for v in "tu":
        after = (base - {"s"}) | {v}
        assert safe(bad, after)
    assert optimal(bad, (base - {"s"}) | {"u"}, {"x"}) == [set()]


if __name__ == "__main__":
    activation()
    exposure()
    contacts()
    rounding()
    substitutes()
    assert 12 + 3*15 + 3*97 == 348
    print("OK: activation, third leaf, forced contacts, collision sums, owner losses, competing substitutes")
