"""Sharper bare allowances. Pass the path to order67_unified_interval."""
import sys
from pathlib import Path
from fractions import Fraction
from itertools import combinations_with_replacement
if not __debug__:
    raise RuntimeError('Enable assertions')
sys.path.insert(0,str(Path(sys.argv[1])/'critical_transfer/round3'))
import Bare, Cap
types=[(d,b) for d in range(8,13) for b in range(min(3,d-8)+1)]
def price(d,b):
    return {8:30,9:60,10:60,11:45,12:-200}[d]-Fraction(51*b,13-d)
for d,b in types:
    for u in range(14-d):
        assert ((13-d-u)*(60*d-price(d,b))+660*(d-8)-51*b+450*u
                <=690+30*Cap.floor(d))
    assert 30*d-price(d,b)>=210
# Bare.exact omits Venn losses of seven or more units. These cannot be near-tight.
assert 7*30+60-3*60-78>6
for k in range(4):
    least=10000
    for row in combinations_with_replacement(types,k):
        if sum(b for d,b in row)>3:
            continue
        ds=[d for d,b in row]
        cost=0
        if k>=2:
            h=max(0,sum(ds)-25+k-2)
            cost=30*h+12*max(0,sum(ds[:2])-2*h)
            if k==3:
                h=max(0,sum(ds)-25)
                cost=min(cost,30*h+12*max(0,sum(ds)-2*h))
            if any(b for d,b in row):
                # Undo the old endpoint price and its constant.
                cost=min(cost,min(Bare.exact(row),default=999)-55+
                         sum(Cap.PRICE[d] for d in ds))
            else:
                cost=min(cost,min(Cap.independent(ds)))
        if cost+60-sum(price(*x) for x in row)-78*(k==3)<=6:print(row,cost+60-sum(price(*x) for x in row)-78*(k==3))
        least=min(least,cost+60-sum(price(*x) for x in row))
    print('k, minimum',k,least)
    assert least>=[60,0,0,78][k]
for k in range(4,14):
    assert 210*k-690>=78+72*(k-3)
assert 25*690+42*60==19770
assert 660*28+450+78*15>19770+102*3
print('At B=3, e=22 the active slack is zero.')
# For j marked contacts at an exterior vertex the loss gives
# 6 eta + 12 times the marked degree sum, after dropping T.
for d,b in types:
    assert 18*d-price(d,b)>=102
    assert 6*d-price(d,b)>=-6
assert 2*138+204>426 and 102*6-168>426
print('At B=3, e=22 in reduced H=42 the marked cut is 0 or 5.')
