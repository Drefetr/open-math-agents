"""Finite replies for ExcessLaw. These checks do not invoke asymptotic cutoffs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, log, log2

from survivor_law import sampling


def replies():
    # K_{u,u}, one deleted vertex, three independent sites.
    # Each site sees its chosen surviving shore. Majority chooses the reply.
    u, k, m, s = 8, 1, 3, 3
    shores = [set(range(u)), set(range(u, 2*u))]
    prob = F(1, 2*u*2**m)
    pi, point, deletion, misses = (Counter() for _ in range(4))
    for y, regions in product(range(2*u), product(range(2), repeat=m)):
        majority = int(sum(regions) >= 2)
        idx = 1-majority
        a = shores[idx]
        t = a-{y}
        j = [i for i, b in enumerate(regions) if b == majority]
        rows = [shores[b]-{y} for b in regions]
        assert all(not rows[i] & t for i in j)
        assert len(j)+len(t) > u
        d = len({y} & a)
        bad = sum(not (a & shores[b]) for b in regions)
        assert d <= min(s-1, bad-1)
        q = a-{idx*u+y % u, idx*u+(y+1) % u}
        assert q <= t and len(q) == u-s+1
        pi[idx] += prob
        deletion[y] += prob
        for x in q:
            point[x] += prob
        for b in range(2):
            if not q & shores[b]:
                misses[b] += prob
    p = max(point.values())
    assert len(point) == 2*u and set(point.values()) == {p}
    assert set(pi.values()) == set(misses.values()) == {F(1, 2)}
    assert sum(v*point[x] for x, v in deletion.items()) == k*p
    for theta in (.01, .1, .5, 1, 3):
        for idx, mass in pi.items():
            x_a = sum(deletion[x] for x in shores[idx])
            rhs = -log(mass)-theta+min(theta*s, m*log((1+exp(theta))/2))
            assert (1-exp(-theta))*x_a <= rhs
            assert (1-exp(-theta))*k*p <= rhs


def mixed():
    for bits in product(range(2), repeat=6):
        # Each response is missed by exactly one short-block orientation.
        assert sum(all(a != b for a, b in zip(bits, other))
                   for other in product(range(2), repeat=6)) == 1
    assert (0.08+log((1+exp(-4))/2))*5/log(2) < -3
    for u in (10**4, 10**6, 10**8):
        r = u-u//2000+1
        n = 2*u*(u+1)
        assert F(n, u**3*r)+F(2*u, 64*r) < F(1, 10)
        assert u//6-(u-r) > u//200


if __name__ == "__main__":
    replies()
    mixed()
    sampling()
    print("Joint excesses, peak prices, tilted bounds and mixed traces passed.")
