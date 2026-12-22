"""Structural comparison for a=25, H<42 and induced e=22. Run after Projection.py."""
from collections import Counter
from pathlib import Path
import sys

from Projection import RECORD, counts, read, save

if not __debug__:
    raise RuntimeError("Enable assertions")


def check():
    possible = []
    # The import for B=2 is the stronger eight floor and weighted replay.
    for B in range(52):
        for u in range(104-2*B):
            K = 103-2*B-u
            if 607*(22+2*B)+397*u > 17807+200*B:
                continue
            assert B <= 4
            if B <= 2 and K < (104,102,100)[B]:
                continue
            cap = 19770 + 102*B - 660*(22+2*B) - 450*u
            if cap < 78*(K-84) or (B <= 3 and cap < 78*15):
                continue
            possible.append((B,u,K,cap-78*15))
    assert possible == [(3,0,97,426)]

    for j in range(14):
        assert max(0,102*j-168) >= 36*(j-1)
    # SmallCut and Eleven cap the support. Only c=5 needs the spoke argument.
    assert [c for c in range(5,12) if 102*c-168*(1 if c <= 8 else 2) <= 426] == [5]
    assert 210*6-690 > 426+78
    # No exterior vertex of marked degree >=8, then exactly one.
    for n in range(1,43):
        assert 102*max(12,3*n+2)-168*n > 426
        q = n-1
        if q == 0:
            assert 102*12-168 > 426
        else:
            assert max(102*(2*q+2)-168*q, 102*(q+10)-168*n) > 426


def reason(H, c, nmax):
    if H == 41:
        return 'two_lows'
    if c < 12:
        return 'small_cut'
    if max(36*(c-nmax),102*c-168*nmax) > 426:
        return 'contact_price'
    return 'open'


def main(work):
    check()
    old = {tuple(k): x for *k,x in read(work / 'Reduced.csv.gz', RECORD + ' Xmin')}
    assert counts(old) == (5995,366,35665)
    decisions = {}
    for k, x in old.items():
        H, a, E, D, e, j = k
        if a != 25 or H == 42 or e != 22:
            continue
        assert j == 1 and 34 <= H <= 41
        nmax = 42 - (x+3)//4
        decisions[k] = x, D-e, nmax, reason(H,D-e,nmax)
    totals = Counter(row[-1] for row in decisions.values())
    assert totals == {'two_lows':112, 'small_cut':12, 'contact_price':9, 'open':319}
    retained = set(old) - {k for k,v in decisions.items() if v[-1] != 'open'}
    assert counts(retained) == (5966,365,35532)
    print('structural screen alone', *counts(retained), sorted(totals.items()))
    save(work, 'Transfer25.csv', RECORD + ' old_Xmin c n_upper reason',
         ((*k,*v) for k,v in sorted(decisions.items())))


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
