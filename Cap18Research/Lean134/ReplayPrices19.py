"""Independent integer readback of the cap-18 price certificate.

Usage: python3 -B ReplayPrices19.py
This checks the digits and the pricing arithmetic using the Lean floor table.
It does not assume or invoke any optimiser. See CompareGraph for the proof
of the floor and PriceClosure19 for the connection to actual walks.
"""

from functools import cache
from math import comb
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Run without -O to enable assertions.')

def source(name):
    return Path(__file__).with_name(name + '.lean').read_text(encoding='utf-8')

table = source('PriceTable19')
prices = [tuple(map(int, row.split(','))) for row in re.findall(r'⟨([0-9, ]+)⟩', table)]
codes = {int(s): int(v,16) for s,v in re.findall(r'\| (\d+) => 0x([0-9A-F]+)', table)}
packed = int(re.search(r'def flo17 .*?0x([0-9A-F]+)', source('CompareData'), re.S)[1],16)
assert len(prices) == 22 and set(codes) == set(range(19,135))

def floor17(m):
    return (packed >> (12*m)) % 4096 if m <= 121 else 100000

@cache
def tangent(m,r):
    return min(2*(d*d + floor17(m-d-1)) + (r-m)*d for d in range(19))

@cache
def branch(s,k,b):
    if k == 0:
        return 1672 if b == 16 else 1264 + 912//s
    l = k+19
    extra = 36*((s+l)*(b+8*k)+8*l*s)//s
    return 56*l + (l*branch(s-1,k-1,b) + extra)//(l-1)

def payment(s,k):
    g = s-19-k
    return (min(branch(s,k,16),branch(s,k,24))
            - 360*min(k,g//11) - 8*(k+19)*min(k,g//18))

@cache
def bill(d,b):
    private = [0]
    for j in range(1,20):
        p = private[-1]+j+1
        private.append(p-p*j%2)
    def column(j):
        return max(min(16+z,2*z+private[j-z]) for z in range(j+1))
    return max(2*(20+(j>1))*(19-d-j) + 2*j*b + (d-b)*column(j)
               for j in range(1,20-d))

def rows():
    for m in range(19):
        if m == 1:
            continue
        for b in range(19-m):
            for a in range(b+1):
                for q in range(m+1):
                    yield m,b,a,q

def host(price):
    r,t,v,f,g,h,u,wp,wn,s,ic,lo,hi,ap,an,sp,sn = price
    w = wp-wn
    on = off = 0
    for m,b,a,q in rows():
        d = m+b
        x = s-a-q
        D = bill(d,b)
        fw = 2*(a+q)*b + q*m - (m==0)*max(0,16*a-D)
        raw = 2*(d-a-q)*a+(m-q)*q
        rev = raw-2*(a==0)*(b-a)
        ht = raw-q-max(4*x-D,2*max(0,x-comb(21-d,3)+1))
        width = 1000*r*(d+b)
        inactive = width+f*(fw-q)+g*(rev-q-max(4*x-D,-2*b))+h*ht-u*a-w*q
        assert inactive <= ic
        off += 1
        if q < 8:
            continue
        on += 1
        M,E = 2*(10-b)+a,q-8
        base = (width + f*(fw-(2*b+m+24+4*(133-d)-D)) + g*rev+h*raw
                +(v-2000*t)*E + u*(b-a)+w*(m-q))
        for k in (lo,hi):
            assert (19+k)*base+1000*(r+t)*(2*(k+1)*M+36*E) <= ap-an+(sp-sn)*k
    assert (on,off) == (1001,6973)

def cell(s,k):
    i = (codes[s] >> (5*k)) % 32
    r,t,v,f,g,h,u,wp,wn,a,ic,lo,hi,ap,an,sp,sn = prices[i]
    assert lo <= k <= hi
    l,j,m = k+19,k+1,133-k
    upper = ((ap-an+(sp-sn)*k)*s + (134-s)*l*(ic+4*(g+h)*max(0,a-s))
             - l*(3*f+v)*(16+8*k))
    lower = 0
    if r+t:
        lower = 1000*(2*l*((134-s)*tangent(m,r)+(s-j)*tangent(m,r+2*t))
                      +(r+t)*payment(s,k)-t*l*(56*s-16*j))
    assert lower > upper
    return lower-upper,s,k,i,lower,upper

if __name__ == '__main__':
    assert tangent(134,0) == 8
    for price in prices:
        host(price)
    margins = [cell(s,k) for s in codes for k in range(s-18)]
    assert len(margins) == 6786
    print(len(prices),'blocks, each covering 1001 active and 6973 inactive row patterns.')
    print(len(margins),'strictly positive margins.')
    print('Minimum (gap, s, k, block, lower, upper)',min(margins))
    print('Cells per block', [sum(x[3] == i for x in margins) for i in range(len(prices))])
