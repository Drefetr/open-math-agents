"""Finite regressions for RegionGame, standard library only."""
from fractions import Fraction as F
from itertools import product
from math import e, exp, prod, log

from coded_veto import subsets


def pentagon():
    pairs = [{i, (i+2) % 5} for i in range(5)]
    independent = [a for a in subsets(5) if any(a <= b for b in pairs)]
    for a in independent:
        assert sum(not a & b for b in pairs) >= 2
    for a in pairs:
        assert sum(bool(a & b) for b in pairs) == 3

    # Uniform dual and product-uniform primal are matching game certificates.
    actions = [(y, x) for y in subsets(5) if len(y) <= 1 for x in independent]
    uniform = [(y, x) for y, x in actions if len(y) == 1 and len(x) == 2]
    for m in (1, 3):
        def payoff(y, x, a):
            return len(y & a)-4*m*int(not x & a)
        dual = max(F(sum(payoff(y, x, a) for a in pairs), 5) for y, x in actions)
        primal = min(F(sum(payoff(y, x, a) for y, x in uniform), len(uniform))
                     for a in pairs)
        assert dual == primal == F(2-8*m, 5)
    for q in range(1, 4):
        traces = list(product(pairs, repeat=q))
        assert all(sum(all(not a & b for a, b in zip(t, r))
                       for r in traces) == 2**q for t in traces)
    assert 1.5*(.08+log(.4+.6*exp(-4))) < -1.2
    assert 2+1.5*log(.4) > 0


def rounding():
    # Check the precise exponential moment against a direct law.
    deletion = [.1, .7, .8, .4]
    misses = [.2]*3
    prob = deletion+misses
    moment = 0
    for b in product((0, 1), repeat=len(prob)):
        mass = prod(p if z else 1-p for p, z in zip(prob, b))
        moment += mass*exp(sum(b[4:])-sum(b[:4]))
    assert moment <= exp((e-1)*sum(misses)-(1-1/e)*sum(deletion))
    assert (e-1) < 4*(1-1/e) and 64*(1-1/e)-1 > 39


def varying():
    # One physical point per proposal, with different induced graphs per site.
    edges = {(0, 1), (1, 2), (2, 3), (3, 4)}
    allowed = [{0, 1, 3}, {0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3}]
    def nbr(v):
        return {(v-1) % 5, (v+1) % 5}
    witness = False
    for centres in product(range(5), repeat=5):
        rows = []
        for v, region in enumerate(allowed):
            proposals = {x for x in range(5) if v in nbr(centres[x])}
            active = proposals & region
            row = active-{y for x, y in edges if x in active}
            witness |= any(x in proposals-region and y in row for x, y in edges)
            assert all(not {x, y} <= row for x, y in edges)
            rows.append(row)
        assert all(not a & rows[(v+1) % 5] for v, a in enumerate(rows))
    assert witness


if __name__ == "__main__":
    pentagon()
    rounding()
    varying()
    print("Primal/dual game, pentagon counts, rounding and varying regions passed.")
