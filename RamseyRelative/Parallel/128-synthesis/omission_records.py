"""Finite checks for OmissionRecords.md, independent of the asymptotic cutoffs."""
from fractions import Fraction as F
from itertools import combinations, product
from assigned_bases import hard_step
from cut_rewiring import edge, conflicts, powers, safe


def price():
    for t in range(1, 6):
        root = 16*t
        cap = (8*root**2)**t
        assert (4*2*root**2)**t == cap
        cycle = {edge(i, (i+1) % 5) for i in range(5)}
        # p0=1/4. Check the three branches of the sampling step.
        cases = {hard_step(weights, cycle, root, cap, 4) for weights in
                 ([1]*5, [0]*5, [cap*root]*5)}
        assert cases == {"peel", "remainder", "saturated"}
    assert F(1, 2)-F(9, 64) > F(1, 3)
    assert F(1, 3)-F(1, 16) > F(1, 4)
    assert max((F(15, 28)-F(1, t))/t for t in range(1, 9)) == F(1, 14)
    for t in range(1, 9):
        assert F(548, 1000)-F(76*t, 1000) <= F(1, t)
    assert F(547, 1000)*F(999, 1000)-F(76, 1000)-F(455, 1000) > F(1, 100)


def branches(d, x, forbidden):
    if x in d:
        return [((), frozenset())]
    def visit(left, code):
        block = next((c-{x} for c in forbidden if x in c and c-{x} <= left), None)
        if block is None:
            return [(code, d-left)]
        return [leaf for bit, point in enumerate(sorted(block))
                for leaf in visit(left-{point}, code+(bit,))]
    return visit(d, ())


def replay():
    base = frozenset(range(5))
    centres = [5, 6, 7, 8]
    triangles = [(0, 1, 5), (1, 2, 5), (1, 2, 6), (3, 4, 6)]
    graph = {edge(i, j) for tri in triangles for i, j in combinations(tri, 2)}
    graph |= {edge(7, 1), edge(7, 4), edge(8, 0)}
    bad = sorted(conflicts(set(range(9)), graph), key=lambda c: tuple(sorted(c)))
    assert not any(c <= base for c in bad)
    # Losing the tip 5 makes 01 bare. The representative stays safe
    # upstairs, while decoded old sets must also be safe downstairs.
    remain = set(range(9))-{5}
    choices = [u for u in safe(remain, {e for e in graph if e <= remain})
               if len(u-base) <= 1]
    assert edge(0, 1) in conflicts(remain, {e for e in graph if e <= remain})
    lengths = set()
    for d in powers(base):
        for x in range(9):
            leaves = branches(d, x, bad)
            for code, omitted in leaves:
                lengths.add(len(code))
                assert len(omitted) == len(code)
                assert sum(len(bits) == len(code) for bits, _ in leaves) <= 2**len(code)
                assert not any(c <= (d-omitted) | {x} for c in bad)
            for target in powers(d):
                if not any(c <= target | {x} for c in bad):
                    assert any(not omitted & target for _, omitted in leaves)
    assert {0, 1, 2} <= lengths
    reuse = outside = False
    for u in choices:
        for order in product(centres[1:], repeat=3):
            if any(any(c <= (base & u) | {x} for c in bad) for x in order):
                continue
            e, naive = set(), 0
            for x in order:
                naive += min(len(o) for _, o in branches(base, x, bad) if not o & u)
                add = next(o for _, o in branches(base-e, x, bad) if not o & u)
                e.update(add)
            assert len(e) <= len(base-u)
            reuse |= naive > len(e)
            outside |= bool(u-base)
    assert reuse and outside


if __name__ == "__main__":
    price()
    replay()
    print("Sampling, price exponents, lost support, branching and omission reuse passed.")
