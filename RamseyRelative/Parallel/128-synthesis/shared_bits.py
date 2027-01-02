"""Structural checks for SharedBits, independent of asymptotic constants."""
from itertools import product
from math import comb, exp, log, isclose
from collections import Counter

from site_pruning import packing
from neighbourhood_codes import peel


def forcing():
    patterns = list(product((-1, 0, 1), repeat=4))
    def occurs(pattern, sample):
        return all(i < 0 or i == x for i, x in zip(pattern, sample))
    for x in product((0, 1), repeat=4):
        live = [b for b in patterns if occurs(b, x)]
        for a in patterns:
            y = tuple(i if i >= 0 else j for i, j in zip(a, x))
            for b in live:
                conflict = any(i >= 0 and j >= 0 and i != j for i, j in zip(a, b))
                assert occurs(b, y) == (not conflict)


def weights():
    # Exact pattern sums on a short rectangle, including overlaps of allowed sets.
    u, j, t, p = 4, 3, 1, 0.3
    b = j-1
    one, zero = p*exp(1/16), (1-p)*exp(p/16)
    mass = 0
    positive = [0.]*(u*j)
    for x in product((0, 1), repeat=u*j):
        if any(sum(x[i*u:(i+1)*u]) < t for i in range(j)):
            continue
        if sum(any(x[i::u]) for i in range(u)) > b:
            continue
        w = one**sum(x)*zero**(len(x)-sum(x))
        mass += w
        for i, val in enumerate(x):
            positive[i] += w*val
    assert mass > 0 and all(isclose(v, positive[0]) for v in positive)
    assert max(positive) <= b*mass/u
    row = zero**(u-b)*sum(comb(b, k)*one**k*zero**(b-k) for k in range(t, b+1))
    assert mass <= comb(u, b)*row**j
    # A finite legal box, evaluated by formulas rather than materializing sites.
    u, m, s, g, h, t, D, degree = 10**10, 5, 2, 2, 1, 3, 2, 1000
    lam = 128*(t+log(2*D))
    p = lam/u
    assert 256*(degree+g+1)*lam <= u
    assert s+h <= u/40 and m*(20*(s+h)/u)**(t-h-1) <= 1
    z = exp(-lam/8)
    assert 2*(degree+g)*p*p+4*D*t*z/u < p/32
    assert 2*D*z < 1/32
    for k in range(1, 6):
        for ell in (0, u, 2*u):
            assert 2*(k/32+ell*p/32) <= (k+p*ell)/16


def shores():
    for u, D in [(5, 1), (6, 3), (7, 5), (8, 12)]:
        q = D.bit_length()
        sizes = [u//q+(i < u % q) for i in range(q)]
        tops = [{(i, a, x) for i, a in enumerate(word) for x in range(sizes[i])}
                for word in product(range(2), repeat=q)]
        assert all(len(t) == u for t in tops)
        freq = Counter(x for t in tops for x in t)
        assert set(freq.values()) == {2**(q-1)} and max(freq.values()) <= D
        for row in tops:
            # Every independent contact row is contained in one of these.
            assert any(not row & top for top in tops)


if __name__ == "__main__":
    forcing()
    weights()
    shores()
    packing()
    peel()
    print("Pattern forcing, signed loads, opposite shores, packing and peeling passed.")
