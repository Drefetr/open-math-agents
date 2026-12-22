"""Closed-neighbourhood comparisons summed over all vertices outside A."""
from functools import lru_cache
from math import comb

from weighted_cost import charge, floor12


@lru_cache(None)
def core(a, j, A, b, h, p, q):
    """Best local contribution given residual degrees b,h and incidences p,q."""
    w = 2*b+h
    m = h-q
    best = None
    for l in range(b, w//2+1):
        r = w-l
        cheap = min(m, l-b)
        cost = (b-p)*w + cheap*l + (m-cheap)*r
        if not A:
            cost += floor12(66-j-l) + floor12(66-j-r)
        best = cost if best is None else min(best, cost)
    return (67-a)*w - 2*best


@lru_cache(None)
def complement(a, j, d, b, k, p, q, target, E=14):
    """The sum with multiplicities must be nonnegative for a valid deletion size j."""
    A = int(k>0)
    h = d-b
    row = sum(comb(p,B)*comb(q,H)*comb(a-A-p-q,j-B-H)
              *core(a,j,A,b-B,h-H,p-B,q-H)
              for B in range(min(j,p)+1)
              for H in range(min(j-B,q)+1))
    return row-(charge(a,j,b,p,E) if d==b else 0)


def complement_tag(a, j, tag, E=14):
    return complement(a,j,*tag[1:],E=E) if tag[0]=='v' else 0


def replay():
    """Enumerate all marked colour counts inside and outside A independently."""
    count = 0
    for j in range(1, 12):
        # The dependence on a outside the minimum is additive.
        a = 34
        for A in (0, 1):
            for b in range(14):
                for h in range(14-b):
                    w = 2*b+h
                    for q in range(h+1):
                        m = h-q
                        best = None
                        for red_active in range(q+1):
                            for red_other in range(m+1):
                                red = b+red_active+red_other
                                blue = w-red
                                cost = red*red_other + blue*(m-red_other)
                                if not A:
                                    cost += floor12(66-j-red) + floor12(66-j-blue)
                                best = cost if best is None else min(best, cost)
                        for p in range(b+1):
                            value = (67-a)*w - 2*((b-p)*w+best)
                            assert core(a,j,A,b,h,p,q) == value
                            count += 1
    print('Checked exterior costs', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for the replay')
    replay()
