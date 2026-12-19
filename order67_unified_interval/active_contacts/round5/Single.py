"""Weighted terminal singleton and diameter certificates under the hypotheses of Single.md."""
from functools import lru_cache
import json
from pathlib import Path

# T12 from ../deletion_rows.py. The index is n-41.
F12 = (91, 97, 104, 112, 120, 128, 136, 146, 157, 167, 178, 190, 201, 213,
       225, 237, 250, 261, 275, 289, 303, 319, 334, 350, 365, 381)
TYPES = tuple((d, p) for d in range(6, 14)
              for p in range(1 + (d if d <= 9 else 17-d)))


@lru_cache(None)
def certificate(a, mixed=False, partial=False):
    """Verify all edge prices and recover the affine upper bound on active losses."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    key = 'mixed26' if mixed and a == 26 else str(a)
    if partial:
        assert a == 27 and not mixed
        key = 'partial27'
    denom = a-int(partial)
    S, V, prices = json.loads(Path(__file__).with_suffix('.json').read_text())[key]
    assert type(S) is type(V) is int and len(prices) == len(TYPES)
    rows = tuple((d, p, *v) for (d, p), v in zip(TYPES, prices))
    for d, p, l, z, b, g in rows:
        assert all(type(x) is int for x in (l, z, b, g)) and min(l, z) >= 0
        if d == p:
            continue
        for h, t, m, y, c, _ in rows:
            if h > t:
                edge = l * (2*denom*h - 2*t*(p == int(partial))) + m * (2*denom*d - 2*p*(t == int(partial)))
                assert denom*(b+c+z*t+y*p) <= edge

    def cost(k, s):
        loss = max(g-l*(18-k-2*s) for _, p, l, _, _, g in rows if p)
        return (5-k-s)*max(0, loss) - V*k

    U = max(cost(k, 0) for k in range(6))
    L = max((cost(k, s)-U+s-1)//s for k in range(5) for s in range(1, 6-k))
    assert all(cost(k, s) <= U+L*s for k in range(6) for s in range(6-k))
    return S, V, U, L, rows


def margin(a, e, u, X, c=0, h=0, partial=False):
    """Return the contradiction margin multiplied by a-int(partial), still in integer price units."""
    # If c>0 there is one mixed high with h bare neighbours and c marked ones.
    S, V, U, L, rows = certificate(a, c > 0, partial)
    denom = a-int(partial)
    P = 67-a-(c > 0)
    q = min(r[2] for r in rows)
    delta0 = (a+P+X-u+h+c) % 2
    W = 603-e//2-u+X-delta0+h-9*(c > 0)

    def score(d, p, l, z, b, g):
        f = 2*F12[66-d-(p == 0)-41]
        avg = (18*a-e-c-2*u) if p == 0 else 0
        if partial:
            f = 2*F12[66-d-(p <= 1)-41] + 9*(p == 0)
            avg = (18*a-e-2*u-36) if p == 1 else 0
        demand = a-p-p*(13-d+p)
        base = l*(f-W) + z*demand + b*(d-p) + g*p
        return denom*(base+q*P*max(9-d, 0)-S*max(d-9, 0)) + l*avg

    R_scaled = min(score(*r) for r in rows)
    loss = 0
    if c:
        # The mixed high has at most h pure neighbours. Each uses one bare slot.
        for d, p, l, z, b, _ in rows:
            if d > p:
                owed = a*(b+z*(h+c-1))
                paid = l*(a*(2*h+c)-(2*h+c-2)*(p == 0))
                loss = max(loss, h*(owed-paid))
    return P*R_scaled + denom*(S*X-a*U-(e+c)*V-u*L-q*P*delta0) - loss


def verifies(a, E, e, u, X):
    """Caller guarantees reduced completed case, H=67-a and pure exterior (c=0)."""
    if not (26 <= a <= 34 and E in (16, 18, 20, 22) and E <= e and e % 2 == 0
            and 0 <= u <= 5*a-e and 0 <= X <= 4*(67-a)):
        return False
    return margin(a, e, u, X) > 0


def verifies_mixed(a, E, e, u, X, c):
    """Caller guarantees reduced completed case, H=67-a and one mixed high."""
    if not (26 <= a <= 28 and E == 16 and E <= e and e % 2 == 0
            and X == 80 and c in (5, 6, 7) and 0 <= u <= 5*a-e-c):
        return False
    return all(margin(a, e, u, X, c, h) > 0 for h in range(6, 14-c))


if __name__ == '__main__':
    from fractions import Fraction
    for X in (79, 80):
        cases = [(a, e, u) for a in range(26, 35)
                 for e in range(16, 27, 2) for u in range(9)]
        assert all(verifies(a, 16, e, u, X) for a, e, u in cases)
        best, key = min((Fraction(margin(a, e, u, X), a), (a, e, u))
                        for a, e, u in cases)
        print('X', X, 'cases', len(cases), 'least margin', best, 'at', key)
    cases = [(a, e, u, c, h) for a in range(26, 29) for e in range(16, 23, 2)
             for u in range(4) for c in (5, 6, 7) for h in range(6, 14-c)]
    assert all(verifies_mixed(a, 16, e, u, 80, c) for a, e, u, c, _ in cases)
    best, key = min((Fraction(margin(a, e, u, 80, c, h), a), (a, e, u, c, h))
                    for a, e, u, c, h in cases)
    print('Mixed X 80 cases', len(cases), 'least margin', best, 'at', key)
