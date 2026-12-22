"""Exact coefficient audit for PureClipping.md. Python 3.9+, no solver."""
from functools import lru_cache
from itertools import combinations_with_replacement


# (scale, incidence prices for e=0,...,5, price per large pure root, K, R).
# For each row, R*E <= K*a + C*n_large.
PRICES = (
    (5, (26, 20, 20, 20, 20, 0), 20, 160, 95),
    (5, (18, 12, 12, 12, 12, 0), 36, 120, 87),
    (17, (27, 14, 0, 0, 0, 0), 204, 237, 266),
)


@lru_cache(None)
def capacity(a, b, p):
    """Upper bound on the uncharged marked continuations at a large pure x."""
    assert 10 <= b <= 13 and 0 <= p <= b and 22 <= a <= 34
    Y = b - p
    r = (17, 8, 3, 0)[b - 10]
    best = 0
    for z in range(min(r, a - p) + 1):
        for s in range(min((14 - b)*Y, a - p - z) + 1):
            used = 2*z
            if b == 11:
                internal = 2*((z*max(0, z - 4) + 1)//2)
                to_singles = max(0, z - 3)*max(0, s - Y)
                used = min(used, 13*z - internal - to_singles)
            if used >= 0:
                best = max(best, s + used)
    return min(best, 195 - 14*b)


def half_loss(a, b, p, e_sum):
    """Guaranteed loss divided by two after aggregating internal charges."""
    assert 0 <= e_sum <= 4*p
    basic = max(0, 8*p + e_sum - capacity(a, b, p))
    return max(basic, int(b == 12 and p == 3))


def donor(a, b, p, e_sum):
    return 2*(b - 9)*p - 2*half_loss(a, b, p, e_sum)


def ceiling(a, n_large):
    return 2*min((K*a+C*n_large)//(2*R) for _, _, C, K, R in PRICES)


def contact_floor(d, b):
    # Imported floor of Order67G11StrongContact, with h=d-b.
    cap = 0
    budget = 0
    for i in range(1, 15-d):
        cap += i+1
        cap -= (i*cap) % 2
        budget = max(budget, 2*(15+int(i > 1))*(14-d-i)+2*b*i+(d-b)*cap)
    return max(0, 4*(66-d)-budget)


def audit():
    for h in range(8, 14):
        for b in range(14-h):
            for k in range(8, h+1):
                e = k-8
                raw = 16*b+(2*b+h-4)*k+18*(h-k)
                assert 6-11*e-raw+contact_floor(b+h, b) >= e*(e-1)
    for b in range(10, 14):
        assert contact_floor(b, b) == 24*b-126
    assert 8*9 >= 2*32
    for scale, w, C, K, R in PRICES:
        assert min(scale, C, R, K) > 0 and min(w) >= 0
        for e in range(6):
            assert scale*(6-11*e-e*(e-1))+(5-e)*w[e] <= K-R*e
    checked = 0
    for b in range(10, 14):
        best = 0
        for p in range(b+1):
            caps = [capacity(a, b, p) for a in range(22, 35)]
            assert caps == sorted(caps)
            for es in combinations_with_replacement(range(5), p):
                value = donor(34, b, p, sum(es))
                best = max(best, value)
                for scale, w, C, K, R in PRICES:
                    assert scale*value <= C + sum(w[e] for e in es)
                checked += 1
        assert best == (10, 16, 16, 8)[b-10]
        print('b', b, 'net cap', best, 'delta by p',
              [capacity(34, b, p) for p in range(b+1)])
    assert capacity(34, 11, 4) == 34
    print(checked, 'donor multisets checked')
    bounds = [ceiling(67-H, H) for H in range(33, 44)]
    assert bounds == [54]*7+[52, 52, 50, 48]
    print('E caps at H=33..43', bounds)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    audit()
