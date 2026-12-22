"""Exact check of the pure slack corollary of TopExchange.md."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product
from TopExchange import D, ROWS, feasible

if not __debug__:
    raise RuntimeError('Enable assertions')


def audit():
    U, V, A, t, R, special = ROWS[5]
    assert not special and (U,V,A,t)==(348,540,-10017,9441)
    assert R == (0, 895, 966, -411, -4008)
    # At L=5 both incidence types use the same price.
    prices = {}
    for d in D:
        for size in range(3):
            for ps in multisets(D, size):
                pairs = feasible(d, ps)
                if pairs:
                    prices[d, ps] = F((U+V)*d*(13-d)+A+t*(d-8)
                                      - min(U*w+V*c for w,c in pairs), 13-d)
    assert min((U+V)*d-prices[d,()] for d in D)==6621

    def costs(degs):
        k = len(degs)
        # Mark contacts incident to an internal bare edge.
        for mask in range(1 << k):
            if any((mask >> i & 1) and d==8 for i,d in enumerate(degs)):
                continue
            for h in product(range(3), repeat=1 if k==2 else 3):
                # h counts pair intersections truncated at two.
                repeat = max(0,sum(degs)+k-25)
                loss = V*max(repeat,sum(h))
                if k==3:
                    loss = min(loss, U+V*max(repeat,sum(max(1,z) for z in h)-1),
                               2*U+V*max(repeat,4))
                total = -loss
                for i,d in enumerate(degs):
                    ps = tuple(p for j,p in enumerate(degs)
                               if i!=j and h[0 if k==2 else 3-i-j] + (mask>>j & 1) <= 1)
                    if (d,ps) not in prices:
                        break
                    total += prices[d,ps]
                else:
                    yield mask.bit_count(),total

    for k in (2,3):
        for ds in multisets(D,k):
            for dirty,value in costs(ds):
                assert value <= R[k]+min(636*(dirty>=2),212*dirty)
    assert max(prices[d,()] for d in D)==R[1]
    for ds in multisets(D,4):
        assert sum(prices[d,()] for d in ds)-V*(sum(ds)+4-25) <= R[4]
    for k in range(5,14):
        assert k*R[1]-V*(9*k-25) <= R[3]-1377*(k-3)
    assert R[0]==R[2]-2*71-824 and R[1]==R[2]-71 and R[3]==R[2]-1377
    assert R[4] <= R[3]-1377
    assert 42*R[2]+41*71-25*A==293908
    assert t+71==9512 and 6621+71==6692 and 1377+71==1448
    assert 9512*25 < 293908-1448*23 == 260604
    assert 824*2 >= 1448
    print('B=0, m=0: 9512 e + 6692 u <= 260604')
    for e in range(16,29,2):
        print(e, (260604-9512*e)//6692)


def passes(e,B,u):
    """Apply after requiring an all-pure exterior."""
    Z = e+2*B
    if B==0:
        return 9512*Z + 6692*u <= 260604
    N = max(41-Z-u, 20 if B==1 else 15 if B<=3 else 0)
    return 9512*Z + 6692*u + 1448*N <= 293908 + (1696*B if B>=2 else 0)


if __name__=='__main__':
    audit()
