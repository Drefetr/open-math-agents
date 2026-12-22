"""Certificate for the induced marked edge bound on 25 positions.

Price each exterior neighbourhood independently, with one set of internal
pair codegrees for all its contacts. See README.md for the graph arguments.
"""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from functools import cache

if not __debug__:
    raise RuntimeError('Assertions required')

# Bounds for the private groups in inactive_recurrence/Coverage.md.
TABLE = {
    8: (17, (21, 27)), 9: (13, (18, 26, 30)), 10: (8, (24, 30, 33, 35)),
    11: (5, (22, 26)), 12: (2, ()), 13: (0, ())
}
DEGREES = range(8, 13)
PRICE = {8: 25, 9: 55, 10: 55, 11: 55, 12: 55}


@cache
def floor(d, extra=0, private=0):
    # extra positions added to the unhit set, private added to a group.
    top, caps = TABLE[d]
    options = []
    for z in range(top-extra+1):
        q = 42-z
        i = top-z-extra
        cap = caps[i] if i < len(caps) else d*min(5, 14-d)
        options.append(q + max(q, 2*q - cap + private))
    return min(options)


@cache
def payment(d, partners):
    # The three arguments are alternatives.
    possible = sorted((p for p, h in partners if h <= 1), reverse=True)
    gain = floor(d, sum(h == 0 for _, h in partners)) - floor(d)
    for i in range(1, min(len(possible), 13-d)+1):
        gain = max(gain, floor(d+i) - floor(d) - 2*sum(13-p for p in possible[:i]))
    if d in (9, 10) and any(h == 2 for _, h in partners):
        gain = max(gain, 1)
    return Fraction(30*gain, 13-d)


def independent(ds):
    # For two or three contacts, eta + T is the sum of shared codegrees.
    # Truncate each individual codegree at three. For h>=3 all its
    # exchange options are identical. Retain the union-size lower bound.
    n = len(ds)
    pairs = list(combinations(range(n), 2))
    for pattern in product(range(4), repeat=len(pairs)):
        lower = max(sum(pattern), sum(ds)-25+n)
        if 3 not in pattern and lower > sum(pattern):
            continue
        partners = [[] for _ in ds]
        for (i, j), h in zip(pairs, pattern):
            partners[i].append((ds[j], h))
            partners[j].append((ds[i], h))
        charges = sum(payment(d, tuple(partners[i])) for i, d in enumerate(ds))
        yield 30*lower + charges


def certify():
    assert [floor(d) for d in TABLE] == [52, 63, 75, 84, 96, 113]
    assert all(floor(d, private=1) == floor(d)+1 for d in (9, 10))
    assert 2*42-13 > 5*13
    for d in DEGREES:
        for slack in range(14-d):
            assert ((13-d-slack)*(60*d-PRICE[d]) + 665*(d-8) + 455*slack
                    <= 715+30*floor(d))

    for k in range(14):
        best = {}
        for ds in combinations_with_replacement(DEGREES, k):
            due = sum(PRICE[d] for d in ds)-55
            if k <= 1:
                offers = {'trivial': 0}
            elif k <= 3:
                # At most one marked contact implies independence. Otherwise
                # bound the marked hits using the smallest marked degree sum.
                h = max(0, sum(ds)-25+k-2)
                two = 30*h + 12*max(0, sum(ds[:2])-2*h)
                offers = {'independent': min(independent(ds)), 'two_marked': two}
                if k == 3:
                    h = max(0, sum(ds)-25)
                    offers['three_marked'] = 30*h + 12*max(0, sum(ds)-2*h)
            else:
                offers = {'union': 30*(sum(ds)-25)}
            for key, value in offers.items():
                gap = value-due
                if key not in best or gap < best[key][0]:
                    best[key] = (gap, ds)
        least = min(x[0] for x in best.values())
        assert least >= (0 if k < 2 else 5 if k == 2 else 88 if k == 3 else 165)
        print('contacts', k, 'minimum gap', least)

    options = [(88*(N-L)+165*L, N, L)
               for N in range(15, 43) for L in range(N+1) if 3*(N-L) <= 25*(N-15)]
    assert min(options) == (1573, 17, 1)
    assert 25*715+42*55-665*28 == 1565 < min(options)[0]
    # The preliminary bound from Prices.md excludes positive B.
    assert 607*28+2*607-200 > 17807
    print('Required', min(options), 'available at Z=28', 1565)
    print('Induced marked excess at most 26, hence at most 113 marked edges.')


if __name__ == '__main__':
    certify()
