"""Simultaneous active-deletion rows for the two triangle-free comparisons.

For fixed (a,j), sum weighted_tag over all columns with multiplicity, obtaining
a nonnegative integer. All j-subsets of A must be valid deletions.
E is any certified even lower bound on critical excess, default 14.
"""
from functools import lru_cache
from math import comb

from contacts import budget, CAP
from deletion_rows import F12, exact


def floor12(n):
    assert 41 <= n <= 66
    return F12[n-41]


def lower(a, b, p, E):
    """Lower bounds on the linear gain and internal edge weight on A outside N."""
    n = a-p
    bare = max(0, 2*n - budget(a, b, p))
    return E + 8*p + 2*bare, max(0, 4*a + E//2 - 12*p)


@lru_cache(None)
def charge(a, j, b, p, E=14):
    """Loss at a pure root of degree b with p active neighbours, summed over deletions."""
    assert 24 <= a <= 34 and 1 <= j <= 11 and 6 <= b <= 13
    assert 0 <= p <= CAP.get(b, b) and E >= 14 and E % 2 == 0
    if p == 0:
        return 0
    n = a-p
    v = max(0, j-p)
    gain, edges = lower(a, b, p, E)
    assert edges >= 0
    total = 0
    for u in range(v+1, j+1):
        # Compare the mean at u outside deletions with the mean at v.
        drop = 2*(floor12(66-b-v) - floor12(66-b-u)) - 18*(u-v)
        numerator = (drop*n*(n-1) + gain*(u-v)*(n-1)
                     + edges*(u*(u-1)-v*(v-1)))
        # Each u-subset has one integer slack, independent of which
        # additional neighbours of the root were deleted.
        denominator = n*(n-1)
        subtotal = max(0, (comb(n, u)*numerator + denominator-1)//denominator)
        total += comb(p, j-u)*subtotal
    return 2*total


def weighted(a, j, d, b, k, p, q, target, E=14):
    original = exact(a, j, int(k>0), d+b, p, q)
    return original - (charge(a, j, b, p, E) if d == b else 0)


def weighted_tag(a, j, tag, E=14):
    return weighted(a, j, *tag[1:], E=E) if tag[0] == 'v' else 0


def replay():
    """Check coefficients by directly counting memberships in each subset size."""
    from fractions import Fraction
    from math import ceil
    count = positive = 0
    for a in range(24, 35):
        for j in range(1, a-22):
            for b in range(6, 14):
                for p in range(CAP.get(b, b)+1):
                    n = a-p
                    v = max(0, j-p)
                    for E in (14, 20, 32, 54):
                        gain, edges = lower(a, b, p, E)

                        def unshifted(u):
                            single = comb(n-1, u-1) if u else 0
                            pair = comb(n-2, u-2) if u >= 2 else 0
                            return (single*(gain-18*n) + pair*edges
                                    - 2*comb(n, u)*floor12(66-b-u))

                        base = Fraction(unshifted(v), comb(n, v))
                        loss = 0
                        ways = 0
                        for u in range(v, j+1):
                            ways += comb(p, j-u)*comb(n, u)
                            partial = unshifted(u)-base*comb(n, u)
                            loss += 2*comb(p, j-u)*max(0, ceil(partial))
                        assert ways == comb(a, j)
                        assert loss == charge(a, j, b, p, E)
                        if p == 0:
                            assert loss == 0
                        elif j == 1:
                            delta = floor12(66-b)-floor12(65-b)
                            assert loss == 2*((2*delta-18)*n+gain)
                        count += 1
                        positive += int(loss > 0)
    print('Checked simultaneous pure charges', count, 'positive', positive)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for the replay')
    replay()
