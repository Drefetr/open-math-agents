"""Finite controls for the three-selection payment. No host search."""
from itertools import combinations, product


def subsets(v):
    for k in range(len(v)+1):
        for a in combinations(v, k):
            yield frozenset(a)


def edge(x, y):
    return frozenset((x, y))


def host(edges):
    vertices = set().union(*edges)
    triangles = {frozenset(t) for t in combinations(vertices, 3)
                 if all(edge(a, b) in edges for a, b in combinations(t, 2))}
    assert not any(all(edge(v, x) in edges for x in t)
                   for t in triangles for v in vertices-t)
    return triangles | {pair for pair in edges if not any(pair <= t for t in triangles)}


def safe(conflicts, s):
    return not any(f <= s for f in conflicts)


def optimal(conflicts, side, entrants):
    best = None
    result = []
    for lost in subsets(side):
        if best is not None and len(lost) > best:
            break
        if safe(conflicts, (side-lost) | entrants):
            best = len(lost)
            result.append(lost)
    assert result
    return result


def price(conflicts, side, entrants):
    return len(optimal(conflicts, side, entrants)[0])


def refund():
    # Block UV, root x, and its two independently paid threatened pairs.
    # t and w belong to other supports. Omitting them instead of the
    # centres fails protection, even at minimum price.
    edges = {edge(*p) for p in ("xu", "xv", "uv", "ua", "ut", "at",
                                 "vb", "vw", "bw", "xk", "rt", "sw")}
    bad = host(edges)
    side, block, keep = map(frozenset, ("abtwk", "uv", "twk"))
    choices = optimal(bad, side, block)
    assert len(choices) == 4 and frozenset("tw") in choices
    for payment in choices:
        revised = (payment-keep) | set("ab")
        assert not revised & keep and len(revised) <= len(payment)
        w = (side-revised) | block
        assert safe(bad, w)
        assert price(bad, w, {"x"}) == price(bad, side, {"x"})+1
    # The star centred at t can touch both u,v only if it cannot
    # simultaneously be a neighbour of their own candidate x.
    near = {edge(*p) for p in ("xu", "xv", "uv", "ut", "vt")}
    host(near)
    assert all(edge(*p) in near | {edge("x", "t")} for p in combinations("xuvt", 2))


def both_accounts():
    for ds, dt, dr, margin, extra in product(range(3), range(3), range(3),
                                            (1, 2), (0, 1, 7)):
        d = ds+dt+dr+margin
        k = 3*d+extra+1
        for gap in range(-3, d+4):
            ct = k+4
            cr = ct+gap
            cw = ct+k
            dw = dt+d+extra
            if cr > ct+d:
                assert cr-k-(dt+ct-k)-dr > margin
            else:
                assert cw-k-dw-(dr+cr-k) > margin
    for d in (1, 2, 7, 91):
        assert 8*d > 3*d+4*d
        assert 40*d > 3*d+36*d
        assert (1024*d-40*d)//3-120*d > 3*d+116*d


def diamonds():
    # Internal tip u and exterior tip x on a nominated edge st.
    bad = host({edge(*p) for p in ("su", "tu", "st", "sx", "tx")})
    assert bad == {frozenset("stu"), frozenset("stx")}
    assert price(bad, set("tu"), {"s"}) == 1
    assert price(bad, set("t"), {"s"}) == 0


if __name__ == "__main__":
    both_accounts()
    refund()
    diamonds()
    print("OK: both deficit accounts, protection refunds, loop exclusion and diamond support")
