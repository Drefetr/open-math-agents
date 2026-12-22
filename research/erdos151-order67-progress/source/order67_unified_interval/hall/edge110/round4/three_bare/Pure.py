"""Exact slack and incidence check for pure e=20, B=3. See Pure.md."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import combinations_with_replacement as multisets
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'edge111'))
# Verify also checks every exterior incidence constraint on import.
with redirect_stdout(StringIO()):
    from Verify import DATA, P, SHAPES, TYPES, floor

EXCESS = 20 + 2*3


def budget(u, N, shape, empty=0):
    allowed = (0, 3 if N == 15 else 4, 3, 4)
    return (25*23 + 42*2 - 22*EXCESS - 15*u - F(11, 4)*N
            + allowed[shape] - 2*empty)


def centre_prices(N, shape):
    raw = DATA[str(N)+str(shape)]
    a = list(map(F, raw['local']))
    assert not a[7]
    x = {tuple(map(int, key.split())): F(v)
         for key, v in raw['incidences'].items()}
    unit = None
    tests = 0
    for d, b in TYPES:
        if not SHAPES[shape][b]:
            continue
        t = 13-d
        entries = [(k, g, z, v) for (p, h, k, g, z), v in x.items()
                   if (d, b) == (p, h)]
        thresholds = ({0} | {g for k, g, z, v in entries} |
                      {floor(d, i)-floor(d) for i in range(t+1)})
        for r in thresholds:
            by = {}
            for k, g, z, v in entries:
                if g > r:
                    continue
                pattern = (k == 1, k == 2, k == 2 and z in (1, 3), k == 2 and z >= 2)
                cost = v + F(r-g, t)
                by[pattern] = min(cost, by.get(pattern, cost))
            for sigma in range(min(3, t)+1):
                for group in multisets(by, t-sigma):
                    one, two, zeros, bare = map(sum, zip(*group)) if group else (0,)*4
                    if one >= 2 or (one and bare):
                        continue
                    if N == 15 and one+two >= 3 and (one or bare):
                        continue
                    distinct = (zeros if (N == 15 and two >= 3) or bare == two
                                else (zeros+1)//2)
                    if r < floor(d, distinct)-floor(d):
                        continue
                    tests += 1
                    score = (sum(by[q] for q in group)
                             + sigma*(2*d-P[d]-15+F(r, t)))
                    fee = a[b] + one*a[4] + two*a[5] + (d-8)*a[6]
                    if sigma:
                        rate = (score-fee)/sigma
                        unit = rate if unit is None else min(unit, rate)
                    else:
                        assert score >= fee
    return a, unit, tests


def verify():
    assert EXCESS == 26 and 25*23+42*2-22*EXCESS == 87
    assert min(2*d-P[d] for d in P) == 15
    assert min(d-P[d] for d in P) == 7
    # Use the unrestricted allowance four before excluding k>=4.
    assert 87 - 15*3 - F(11, 4)*15 + 4 < F(25, 4)
    assert max(budget(3, 17, s) for s in range(4)) < 0
    print('u N shape centre_tests slack_rate lower budget gap')
    for N in (15, 16):
        for shape in range(4):
            a, unit, tests = centre_prices(N, shape)
            for u in ((3, 0) if N == 15 else (3,)):
                bounds = []
                for empty in range(1+(N+u-15)//2):
                    one = N+u-15-2*empty
                    two = 42-N-empty-one
                    assert one+2*two+3*N == 99-u
                    counts = SHAPES[shape] + (one, two, EXCESS)
                    lower = sum(z*v for z, v in zip(a, counts)) + u*unit
                    cap = budget(u, N, shape, empty)
                    bounds.append((lower-cap, lower, cap))
                gap, lower, cap = min(bounds)
                if u == 3:
                    assert gap > 0
                print(u, N, shape, tests, unit, lower, cap, gap)


if __name__ == '__main__':
    verify()
