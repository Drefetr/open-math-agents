"""Transfer and strict inequality arithmetic, standard Python 3.10+."""
from collections import Counter
from itertools import combinations_with_replacement as multisets
from pathlib import Path
import csv
import hashlib

if not __debug__:
    raise SystemExit("Enable assertions.")
base = Path(__file__).resolve().parent
# Imported values by order of W, from Order67Private44.
caps = {8: {17:25, 16:28}, 9: {13:18, 12:28, 11:31, 10:34},
        10: {8:31, 7:32, 6:34, 5:39}, 11: {5:22}, 12: {2:24}, 13: {0:13}}

def floors(q, d):
    y = 67-q
    xbound, wbound = [], []
    for n in range(max(caps[d])+1):
        p = y-n
        for r in range(d+1):
            cap = min((d-r)*min(5,14-d), caps[d].get(n,100))
            if d == 10 and n in caps[d]:
                # The table bounds excess over three even with empty groups.
                cap = min(cap, caps[d][n]-3*r)
            xbound.append(max(2*p,3*p-cap))
            wbound.append(max(p,2*p-cap-r,(xbound[-1]+1)//2))
            if d == 12 and q == 23 and wbound[-1] <= 60:
                assert (p,r,cap)==(42,0,24) and 2*p-r-60 == 24
    return min(xbound),min(wbound)

for q, required in [(22,[(59,30),(71,36),(80,41)]),
                    (23,[(56,28),(68,34),(77,39),(87,47),(0,60),(119,61)])]:
    for d,(X,w) in enumerate(required,8):
        x0,w0 = floors(q,d)
        assert x0>=X and w0>=w, (q,d,x0,w0)
        print('q, d, lower X, lower w',q,d,x0,w0)

for k in range(14):
    for deg in multisets((8,9,10),k):
        D=sum(deg)
        r,n=deg.count(8),deg.count(9)
        cap=min(D,22)
        if k==2:
            assert 3*cap+D <= 5*(7*k+4)
            cap=min(cap, D-2 if 10 in deg else D)
        assert cap<=7*k+4
        goal=20*(5*k+8-r)-5*n
        if k==2:
            assert 16*D <= goal
            if 10 not in deg:
                assert 20*D<=goal+5*n  # disjoint waiver
            assert 20*(D-(2 if 10 in deg else 1))<=goal
        elif k==3:
            assert max(20*20,4*(3*23+D),4*(3*22+D+10))<=goal
        else:
            assert 20*min(D,23)<=goal
    for deg in multisets((8,9),k):
        D=sum(deg)
        cap=5*(4*k+8)
        if k==2:
            assert 5*(D-2*(9 in deg))<=cap
        elif k==3:
            assert max(5*20,3*23+D,3*22+D+(7 if 9 in deg else 8))<=cap
        else:
            assert 5*min(9*k,23)<=cap

for q in (22,23):
    for f in range(q+1):
        for b in range(0,q-f+1,2):
            a=q-b-f
            if q==22:
                if 59*a+71*b+80*f <= 40*a+36*b+30*f+7*(5*a+4*b+3*f)+180:
                    assert b+2*f<=22
            else:
                for z in range(5*a+4*b+3*f+1):
                    E=5*a+4*b+3*f-z
                    # Substitute the lower bound on 4g+J in the coverage estimate.
                    if (4*(56*a+68*b+77*f+8*z+5*a)+4*b-z-5*a
                        <= 4*(40*a+36*b+30*f+5*E+352+z)):
                        assert 73*(b+2*f)+3*f+47*z<=1891 and b+2*f<=24
assert 27+33*22 > 4*93+352
for H in range(13):  # local count in Charge18
    for z in range(96):
        slack=732-4*z-(741-H)
        if slack<0: continue
        assert z==0 and H>=9
        if H==9: assert slack==0 and 2*7<15
        elif H<12: assert slack+7+5<15
        else: assert slack+7<15
for b in range(0,19,2):
    assert 552+3*b>276+18*b
for H in range(24,44):
    assert all(0<=67-H-q<22 for q in (22,23))
    assert 67-H-(44-H)==23
    if H>=33: assert 67-H-24+13<=23
print('Exterior counts, private floors, per-vertex charges and final reversals passed')

tested=0
for M in range(96,109):
    for f in range(M-96+1):
        b=2*(M-96-f)
        for s in range(f+1):
            # Substitute J >= D - drops in (3), then D >= 120+5s-M+Z.
            # Taking Z=0 minimises the left side after substitution.
            drops=0 if s==0 else f-s
            assert 3*(120+5*s-M)-2*drops > b+f+9*s
            tested+=1
print('Strict arithmetic passed for',tested,'triples (M,f,s)')

for name, digest in [
    ('ten44.csv','5765b56d975c2807a08a633cb918287f7af42738ad5ee9ca4a82ebfe31e66d47')]:
    assert hashlib.sha256((base/name).read_bytes().replace(b'\r\n',b'\n')).hexdigest()==digest
with (base/'ten44.csv').open() as f:
    reader=csv.reader(f)
    next(reader)
    rows=Counter()
    pops=set()
    for row in reader:
        a,b,f,j,k,t,e,flag=map(int,row)
        M=96+b//2+f
        assert a+b+f==24 and b%2==0 and f>0
        assert j+k>=3 and 11<=t<=16 and e==M-80+t-j-2*k
        rows[M]+=1
        pops.add((M,f))
assert rows=={105:364,106:637,107:776,108:615}
assert pops=={(m,f) for m,lo,hi in [(105,1,6),(106,1,9),(107,1,10),(108,4,9)]
             for f in range(lo,hi+1)}
print('Checkpoint 44 with a ten:',len(pops),'populations,',sum(rows.values()),'ten profiles')
