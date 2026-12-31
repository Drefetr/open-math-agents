"""Small structural controls for AnchorDominance.md."""
from fractions import Fraction
from itertools import combinations
from cut_rewiring import edge, powers
from shore_copies import neighbours


def independent(u, g):
    return not any(e <= u for e in g)


def check(f, pairs):
    vertices = set().union(*f)
    assert all(not (neighbours(f, i) & neighbours(f, j)) for i, j in f)
    ends = set().union(*pairs)
    assert len(ends) == 2*len(pairs)
    assert {e for e in f if e <= ends} == pairs
    b = max(len(u) for u in powers(vertices) if independent(u, f))
    tail = vertices - ends
    g = {e for e in f if e <= tail}
    base = max(len(u) for u in powers(tail) if independent(u, g))
    for i, j in pairs:
        g.update(edge(x, y) for x in tail & neighbours(f, i)
                 for y in tail & neighbours(f, j))
    alpha = 0
    for u in powers(tail):
        if independent(u, g):
            extra = {next(i for i in e if not u & neighbours(f, i)) for e in pairs}
            assert independent(u | extra, f)
            alpha = max(alpha, len(u))
    t, d = len(pairs), len(tail)
    expectation = sum(Fraction(1, 1+len(neighbours(g, i))) for i in tail)
    assert expectation <= alpha <= b-t
    assert 2*len(g) <= b*d+2*t*b*b
    assert d*d <= (b-t)*((b+1)*d+2*t*b*b)
    return base, alpha, b-t


def scalar():
    # The most favourable width is w=p=r+lambda. At M(c) equal
    # to the ordinary merge floor, compare the residual margin.
    def margin(r, b, t, credit):
        return r+credit-2*t-min(r, b)-1
    for t in (1, 4, 17):
        b = 7*t+4
        assert margin(b, b, t, t) == -t-1
        assert margin(b-1, b, t, t) < 0
        assert margin(b+t+1, b, t, t) == 0
        assert margin(b+t+2, b, t, t) == 1
    print("Balanced exclusion and strict scalar boundary passed")


if __name__ == "__main__":
    for t in (1, 2, 3):
        f = {edge(5*j+i, 5*j+(i+1) % 5) for j in range(t) for i in range(5)}
        pairs = {edge(5*j, 5*j+1) for j in range(t)}
        assert check(f, pairs) == (2*t, t, t)
    matching = {edge(2*i, 2*i+1) for i in range(3)}
    assert check(matching, matching) == (0, 0, 0)
    cube = {edge(x, x ^ bit) for x in range(8) for bit in (1, 2, 4)}
    check(cube, {edge(0, 1), edge(6, 7)})
    print("Matched endpoints, simultaneous extension and zero remainder passed")
    scalar()
