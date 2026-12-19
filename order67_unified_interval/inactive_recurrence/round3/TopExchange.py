"""Verify the pure a=25, e=28 exclusion in TopExchange.md. No solver."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as multisets
from pathlib import Path
import csv
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
D = range(8, 13)
Z = (17, 13, 8, 5, 2, 0)
CAPS = ((21, 27), (18, 26, 30), (24, 30, 33, 35), (22, 26), (), ())
# U,V,A,t, caps R0..R4 and optional lower bounds on nontriple prices
ROWS = {
    3: (300, 600, -9720, 9360, (0, 1200, 1200, -660, -4200),
        {(8, ()):585, (8, (8,)):600, (8, (9,)):540, (8, (10,)):390, (9, ()):1200}),
    4: (1200, 2340, -35485, 36185, (0, 4395, 5630, 0, -8160),
        {(8, ()):4395, (8, (8,)):2815, (8, (9,)):2515, (8, (10,)):2815}),
    5: (348, 540, -10017, 9441, (0, 895, 966, -411, -4008), {})
}


@cache
def extension(d, w, c, count, costs):
    """Take len(costs) partners into S, leave count other partners in W."""
    n = len(costs)
    size = d+n
    inc = sum(costs)
    # All new anchors, if any, share one contact y.
    for reached in range(c, min(42, c+inc-max(0, n-1))+1):
        z = 42+count-reached
        idx = Z[size-8]-z
        if idx < 0:
            continue
        caps = CAPS[size-8]
        limit = caps[idx] if idx < len(caps) else size*min(5, 14-size)
        required = 2*reached-w-inc
        if required > limit:
            continue
        each = 14-size
        if size == 10 and z == 7 and required >= 30:
            each = 3
        # New groups cannot use the shared position when n is two.
        if required > d*each+sum(min(each, b-(n >= 2)) for b in costs):
            continue
        # All new positions except at most 'each' per anchor must
        # either share a hit or be private to a different anchor.
        if any(reached-c > inc-b+each for b in costs):
            continue
        return True
    return False


@cache
def feasible(d, partners):
    if d+len(partners) > 13:
        return frozenset()
    return frozenset((w, c) for c in range(42-Z[d-8], 43)
                     for w in range(c, min(5*d, 2*c)+1)
                     if all(extension(d, w, c, len(partners)-mask.bit_count(),
                                      tuple(13-p for j, p in enumerate(partners) if mask >> j & 1))
                            for mask in range(1 << len(partners))))


def audit(limit):
    U, V, A, t, bound, special = ROWS[limit]
    assert U > 0 and V > 0

    @cache
    def price(d, partners, triple):
        choices = feasible(d, partners)
        if not choices:
            return None
        b = 13-d
        residual = (U+V)*d*b + A + t*(d-8)
        if not triple:
            value = F(residual-min(U*w+V*c for w, c in choices), b)
            return max(value, special.get((d, partners), value))
        h = min(b, limit)
        # For each possible original score choose the cheapest allowed
        # nontriple incidence independently. The common (w,c) is essential.
        return max(F(residual-U*w-V*c-(b-h)*price(d, other, False), h)
                   for other in [()]+[(p,) for p in D]
                   for w, c in choices & feasible(d, other))

    def per_high(degrees):
        k = len(degrees)
        for pattern in range({2:2, 3:8}.get(k, 1)):
            g = pattern.bit_count()
            h = max(0, sum(degrees)-25+k)
            if k == 3:
                loss = min(V*max(h, 2*g), V*max(h, 2+g)+U, V*max(h, 4)+2*U)
            elif k == 2:
                loss = V*max(h, 2*g)
            else:
                loss = V*h
            total = -loss
            for i, d in enumerate(degrees):
                ps = tuple(p for j, p in enumerate(degrees)
                           if i != j and k in (2, 3)
                           and not (pattern >> (0 if k == 2 else 3-i-j) & 1))
                value = price(d, ps, k == 3)
                if value is None:
                    break
                total += value
            else:
                yield total

    for k in range(5):
        largest = max(cost for ds in multisets(D, k) for cost in per_high(ds))
        assert largest == bound[k], (limit, k, largest, bound[k])


def main(path):
    for limit in ROWS:
        audit(limit)
    with path.open(newline='') as src:
        assert next(src).strip() == 'k0,k1,k2,k3,k4'
        rows = [tuple(map(int, row)) for row in csv.reader(src)]
    # Rebuild the complete imported histogram relaxation as a cross-check.
    expected = set()
    for L in (0, 1):
        for N in range(17, 23):
            if N == 17 and L == 0:
                continue
            for k0 in range((N+L-13)//2+1):
                k1 = N+L-13-2*k0
                if 55*k0+70*N+215*L <= 1565:
                    expected.add((k0, k1, 42-N-k0-k1, N-L, L))
    assert set(rows) == expected and len(rows) == len(expected) == 20
    print('k0,k1,k2,k3,k4,limit,contradiction')
    for row in rows:
        limit = min(5, max(3, row[3]+row[4]-15))
        U, V, A, t, bound, _ = ROWS[limit]
        gap = 25*A + 28*t - sum(n*r for n, r in zip(row, bound))
        assert gap > 0
        print(*row, limit, gap, sep=',')


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else
         Path(__file__).resolve().parents[1]/'closure43'/'top_counts.csv')
