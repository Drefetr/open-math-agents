"""Finite controls for SupportedPools.md. No Ramsey table or order search."""
from collections import Counter
from fractions import Fraction as F
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def graph():
    # A diamond fan with repeated interior and exterior witnesses.
    x = set(range(8))
    r = {8, 9, 10}
    g = {edge(i, i+1) for i in (0, 2, 4)}
    for base, tips in [(0, [6, 7, 8, 9]), (2, [6, 8, 10]), (4, [7, 8])]:
        for t in tips:
            g.update({edge(base, t), edge(base+1, t)})
    return x, r, g


def tips(g, e, vertices):
    u, v = e
    return nb(g, u) & nb(g, v) & vertices


def check():
    x, r, g = graph()
    bad = conflicts(x | r, g)

    def joint(d, exterior):
        return not any(b <= d | exterior for b in bad)

    def subsets(y):
        return safe(y, {e for e in g if e <= y})

    assert all(joint({i}, r) for i in x)
    assert len(tips(g, edge(0, 1), r)) == len(tips(g, edge(0, 1), x)) == 2
    for y in powers(x):
        if not y:
            continue
        inside = {e for e in g if e <= y}
        choices = subsets(y)
        for exterior in powers(r):
            u = max(len(d) for d in powers(y) if joint(d, exterior))
            supported = {e for e in inside if tips(g, e, exterior) and tips(g, e, y)}
            total = 0
            for a in y:
                neighbours = nb(g, a) & y
                pins = {e for e in supported if e <= neighbours}
                total += len(pins)
                assert len(neighbours)**2 <= u*(len(neighbours)+2*len(pins))
                for d in powers(neighbours):
                    assert joint(d, exterior) == (not any(e <= d for e in pins))
            assert total == sum(len(tips(g, e, y)) for e in supported)
            assert total <= u*len(supported)
            for d in choices:
                # Distinct exterior tips. The two internal tips may coincide.
                used, charged = set(), set()
                for e in sorted(supported, key=sorted):
                    available = tips(g, e, exterior)-charged
                    if e <= d and not e & used and available:
                        used.update(e)
                        charged.add(min(available))
                assert len(used) == 2*len(charged)
                assert joint(d-used, exterior-charged)

    # Force both repeated use and saturation, recomputing internal support.
    for capacity in (1, 2, 3):
        left, load = x.copy(), Counter()
        while True:
            moves = [(sorted(e), t, w) for e in g if e <= left
                     for t in tips(g, e, r) if load[t] < capacity
                     for w in tips(g, e, left)]
            if not moves:
                break
            e, t, w = min(moves)
            left -= set(e) | {w}
            load[t] += 1
        assert max(load.values()) == min(2, capacity)
        assert len(left)+3*sum(load.values()) == len(x)
        unsaturated = {v for v in r if load[v] < capacity}
        assert all(joint(d, unsaturated) for d in subsets(left))


def parameters():
    beta = F(1, 3)+F(1, 2000)
    assert 1-(3-F(1, 1000))*beta < 0
    assert -1+F(5, 7)+F(1, 4) < 0
    for alpha in (F(0), F(1, 4), F(1, 8)):
        z = min((1-2*alpha)/7, (3-2*alpha)/29)
        lam = 1-3*z+z/1000
        assert max(5*(1+z)/8+alpha/4, (1+z)/2+alpha) < lam


if __name__ == "__main__":
    check()
    parameters()
    print("Tip multiplicities, neighbourhood bounds, both packings and exponents passed.")
