"""Finite local examples for FixedWitnesses. No host enumeration."""
from fractions import Fraction
from exchange_prices import triangles
from protected_payment import edge, host, price, safe, subsets


def controls():
    # a/b are alternatives. x is common, y and w are private to a.
    # u,v see b,x and are separately blocked by y and w.
    base = triangles("abx", "axy", "axw", "axp", "bxu", "bxv", "xuy", "xvw")
    for mode in ("absent", "moving", "fixed"):
        edges = base.copy()
        fixed = set("puv")
        if mode != "absent":
            edges |= triangles("bxz")
        if mode == "moving":
            edges.add(edge("z", "c"))
        if mode == "fixed":
            fixed.add("z")
        bad = host(edges)
        outside = set("xyw")
        assert safe(bad, outside)
        choices = [{"z"}, {"c"}] if mode == "moving" else [set()]
        for other in choices:
            common = fixed | other
            row_a, row_b = common | {"a"}, common | {"b"}
            assert safe(bad, row_a) and safe(bad, row_b)
            for X in subsets(outside):
                gap = price(bad, row_a, X) - price(bad, row_b, X)
                assert gap == int(X == outside and "z" not in common)
        # Even the moving example passes every test with at most two
        # exterior points, on all choices of both switches.
        for X in subsets(outside):
            if len(X) <= 2 or mode == "fixed":
                values = {price(bad, fixed | other | {s}, X)
                          for other in choices for s in "ab"}
                assert len(values) == 1
        roots = {z for z in fixed if all(edge(z, v) in edges for v in "bx")
                 and all(edge(z, v) not in edges for v in "ayw")}
        assert roots == ({"z"} if mode == "fixed" else set())


def margins():
    # Nominal savings in powers of C, in units of epsilon.
    for beta, gamma in [(Fraction(1, 10), Fraction(1)), (0, Fraction(1, 10))]:
        contact = gamma / 3
        assert gamma - 2*contact == contact
        assert contact > 2*beta


if __name__ == "__main__":
    controls()
    margins()
    print("OK: separate vs common witnesses, movable escape, fixed repair, both margins")
