"""Exact mixed-high pricing with at most one internal bare edge.

Run python3 -B Triple42.py [H42.csv] from the round3 directory.
"""
from functools import cache
from itertools import combinations_with_replacement as multisets, product
from pathlib import Path
import csv
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
EXTRA = (0, 0, 0, 0, 5, 10, 63, 356)
SINGLE = {5: 412, 6: 597}


@cache
def extra(n, m):
    # Minimum extra over the marked contact counts at the n mixed highs.
    if not (0 <= m <= 7*n):
        raise ValueError('invalid marked cut')
    if n == 0:
        return 0
    return min(EXTRA[j]+extra(n-1, m-j)
               for j in range(max(0, m-7*(n-1)), min(m, 7)+1))


def charge(n, m):
    if n == 1 and m in SINGLE:
        return SINGLE[m]
    return 56*m + 46*(m-3*n) + extra(n, m)


def passes(e, D, B, u, m5, m6, m7):
    """Necessary mixed-high test. Leave pure and B>=2 to other tests."""
    n = m5+m6+m7
    if B >= 2 or n == 0:
        return True
    m = D-e-u
    if not (5*m5+4*m6+3*m7 <= m <= 5*m5+6*m6+7*m7):
        return False
    if m < 3*n+2 or (n == 2 and m < 9):
        return False
    N = 24 if B == 0 and e+u >= 25 else 20
    return (665*(e+2*B) + 455*u + 58*N + 12*max(0, N-n) + charge(n, m)
            <= 20185 + 120*B)


def verify():
    # Independent lower bounds for all j=0 pairs and triples.
    closure = Path(__file__).resolve().parents[1]/'closure43'
    sys.path.insert(0, str(closure))
    from repay import read, floor, premium, slack
    from extras import big
    import top

    r = next(row for row in read() if row.t == 665)
    assert r == (25,30,30,25,55,55,55,55,55,58,56,25,715,665,0,46)
    assert r.C*25 + r.R*42 == 20185
    assert min(premium(r,d) for d in range(8,13)) >= 0
    assert min(slack(r,d) for d in range(8,13)) == 455
    x = {d: floor(25,d,30,30) for d in range(8,14)}

    def payment(d, partners):
        partners.sort(reverse=True)
        g = max(x[d+h] - x[d] - 60*sum(13-p for p in partners[:h])
                for h in range(min(13-d, len(partners))+1))
        return g*(60//(13-d))

    for k in (2,3):
        minima = [10**9]*(k+1)
        for ds in multisets(range(8,13),k):
            for dirty in range(1<<k):
                if any(d==8 and (dirty>>i&1) for i,d in enumerate(ds)):
                    continue
                for h in product(range(3), repeat=(1 if k==2 else 3)):
                    cost = 60*(30*max(sum(ds)+k-25, sum(h))
                               +55-sum(r[d-5] for d in ds))
                    for i,d in enumerate(ds):
                        ps = [p for j,p in enumerate(ds) if i!=j and
                              h[0 if k==2 else 3-i-j]+(dirty>>j&1)<=1]
                        cost += payment(d, ps)
                    flag = dirty.bit_count()
                    minima[flag] = min(minima[flag], cost)
        print('K',k,'by dirty count',*(m//60 for m in minima))
        assert minima == ([0,-15*60,-25*60] if k==2 else [70*60,67*60,40*60,40*60])

    # Marked incidences at small K need no insertion or dirty penalty.
    for k in range(1,4):
        for ds in multisets(range(8,13),k):
            for j in range(1,k+1):
                cap = 25-k+(j if j>=2 else 0)
                eta = max(0,sum(ds)-cap)
                cost = 30*eta + 12*max(0,sum(ds[:j])-2*eta)
                assert cost+55-sum(r[d-5] for d in ds) >= (
                    58*(k==3)+56*j+46*(j-3))
    assert big(r) == (227,263,101,5,5,10,63,356)
    assert EXTRA == (0,0,0,0)+big(r)[4:]
    assert SINGLE == {5:412,6:597}
    top.verify()  # Also checks the two single-mixed charges.
    assert 8*15 == 120
    # For e=26 and B=1 check even a relaxation ignoring u and all
    # constraints on the mixed counts except their cut and degree limits.
    for n in range(1,43):
        for m in range(max(3*n+2,9 if n==2 else 0),7*n+1):
            assert 58*20+12*max(0,20-n)+charge(n,m) > 20185+120-665*28
    print('All mixed e=26, B=1 excluded')


def scan(path):
    from collections import Counter
    before,after = Counter(),Counter()
    with path.open(newline='') as src:
        for row in csv.DictReader(src):
            e,D,B,u,f,g,h = (int(row[k]) for k in ('e','D','aa','u','m5','m6','m7'))
            before[e] += 1
            if passes(e,D,B,u,f,g,h):
                after[e] += 1
                assert e != 26 or B != 1 or f+g+h == 0
    print('e,before,after')
    for e in sorted(before):
        print(e, before[e], after[e], sep=',')
    print('total',sum(before.values()),sum(after.values()))


if __name__ == '__main__':
    verify()
    if len(sys.argv) > 1:
        scan(Path(sys.argv[1]))
