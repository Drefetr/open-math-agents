"""Exact triangle-free comparison floors and a retained-neighbour test.

The only graph data are the proved cap-13 edge floors.
No LP solver, generated price table or floating-point arithmetic is used.
"""

from functools import cache
from typing import NamedTuple
from math import comb


# CompareInfra.CoreBand.core13Floor, including its extension to 76.
_CORE13 = (
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 16, 19, 22, 25, 28, 31, 35, 40, 45, 49, 54, 59, 64,
    70, 76, 82, 88, 93, 100, 106, 113, 122, 130, 137, 146, 155, 164, 174,
    183, 192, 203, 214, 224, 236, 247, 260, 272, 285, 296, 310, 324,
    337, 351, 366, 382, 398, 414, 430, 447, 464,
)
IMPOSSIBLE = 100000  # arbitrary valid edge floor beyond the first exclusion


def _seed(m):
    return _CORE13[min(m, len(_CORE13) - 1)]


def _check(C, m, minimum=14):
    if type(C) is not int or C < minimum or type(m) is not int or m < 0:
        raise ValueError(f"need integer C >= {minimum} and integer m >= 0")


class Step(NamedTuple):
    edges: int
    rule: str
    slope: int = 0
    intercept: int = 0


def _step(C, m, child):
    """Generate a line certificate or a strict stopping certificate."""
    if m <= C:
        return Step(0, "zero")
    costs = [d*d + child(m-d-1) for d in range(C+1)]
    if all(2*f > m*d for d, f in enumerate(costs)):
        return Step(IMPOSSIBLE, "strict")
    # Intercept maximised for each admissible nonnegative integer slope.
    def line(a):
        u = min(f - a*d for d, f in enumerate(costs))
        return (-((-m*u)//(m-2*a)), a, u)
    edges, a, u = max(line(a) for a in range((m+1)//2))
    if edges >= IMPOSSIBLE:
        raise OverflowError("increase IMPOSSIBLE for this order range")
    return Step(edges, "line", a, u)


@cache
def _steps(C):
    """All finite floors followed by one certificate of impossibility."""
    if C == 14:
        child = lambda m: _seed(m)
        stop = C*(C+3)//2 + 1  # generous search limit, no endpoint as input
    else:
        prev = _steps(C-1)
        child = lambda m: prev[min(m, len(prev)-1)].edges
        stop = (len(prev)-1) + C + 1  # every child is then impossible
    rows = []
    for m in range(stop+1):
        z = _step(C, m, child)
        rows.append(z)
        if z.edges == IMPOSSIBLE:
            return tuple(rows)
    raise ArithmeticError("failed to find a strict stopping certificate")


def certificate(C, m):
    """The checkable reason for the result at (C,m)."""
    _check(C, m)
    rows = _steps(C)
    if m >= len(rows):
        return Step(IMPOSSIBLE, "restriction")
    return rows[m]


def pure_floor(C, m):
    """Same construction using precisely the seed and line rule of Lean134."""
    _check(C, m, 13)
    return _seed(m) if C == 13 else certificate(C, m).edges


def pure_threshold(C):
    _check(C, 0)
    return len(_steps(C)) - 1


class Retained(NamedTuple):
    gap: int             # positive means contradiction IF child colourable
    d: int               # ambient degree of root
    i: int               # retained independent marked neighbours
    h: int               # marked neighbours in active support
    m: int               # child order
    u: int               # remaining active positions (possibly extrapolated)
    A: int               # lower bound on active deficit
    D: int               # lower bound on exterior deficit
    R: int               # upper bound on combined deficit


def retained_row(C, n, d, h, i, s=19, E=16, a=0, *, maximal=True):
    """One active root. For a direct floor test omit s,E,a and use monotonicity.
    A child at or above pure_threshold(C-1) still needs colourability for this test.
    """
    m = n - 1 - d + i
    u = s - 1 - h - a + i
    t = (h-i)**2 // 4
    if maximal and i < 6:
        t = min(t, (i-1)*(h-i)//2)
    f = C - d
    A = 6*s + E + 2 + 2*a - 2*t
    D = 2*max(0, m-u-i*(C-8)-(d-i)*(f+1)-comb(f+3, 3)+1)
    R = 2*(C-1)*m - 4*pure_floor(C-1, m)
    return Retained(A+D-R, d, i, h, m, u, A, D, R)


def _choices(h):
    # For 8 or more marked neighbours, the guaranteed minimum is three.
    for i, upper in ((3, 8), (4, 13), (5, 17), (6, h)):
        if h <= upper:
            yield i


def active_possible(C, n, s, k, d, w, a, B, N):
    """Necessary condition for one active row under the q=19,beta=16 walk.
    B,N are valid host bounds at cap C-1. A True result is inconclusive.
    """
    if not (8 <= w <= d <= C and 0 <= a <= d-w and w+a < s and 19+k <= s <= n):
        return False
    E = max(16+8*k, w-8)
    for i in _choices(w):
        for j in range(i, 2, -1):
            row = retained_row(C, n, d, w, j, s, E, a, maximal=(j == i))
            colourable = row.m >= B or row.u < 19
            if row.m >= N or (colourable and row.gap > 0):
                break
        else:
            return True
    return False
