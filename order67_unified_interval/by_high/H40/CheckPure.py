"""Replay the pure bound with exact pairwise overlaps and exclusive Venn cells."""
from itertools import combinations_with_replacement as multisets, combinations, product
from functools import cache
from pathlib import Path
import csv
if not __debug__:raise RuntimeError("assertions required")

# Use the weaker cap 40 instead of 27 on eight anchors at W order 16.
caps={8:[21]+[40]*17,9:[18,26,30]+[45]*11,10:[24,30,33,35]+[40]*5,
      11:[22,26,33,33,33,33],12:[24]*3,13:[13]}
D=range(8,13)
P={8:174,9:234,10:249,11:279,12:279}
def allowed(d,c,w,free=0,weak=0):
    z=40-c+free
    return (d<=13 and 0<=z<len(caps[d]) and c<=w<=2*c
            and 2*c-w+weak<=caps[d][~z])
F={d:min(c+w for c in range(41)for w in range(5*d+1)if allowed(d,c,w))for d in D}

@cache
def insertion(d,c,w,add):
    a=sum(13-p for p in add)
    if d+len(add)>13:return False
    # New contacts cost >=1 incidence, all but private ones cost >=2.
    for gain in range(min(40-c,a-len(add)+1)+1):
        if 2*gain-a>len(add)*(14-d-len(add)): continue
        if len(add)==1 and gain>13-d:continue
        if any(allowed(d+len(add),c+gain,v)for v in range(w,w+a+1)):return True
    return False

@cache
def fee(d,add,b):
    best=10000
    if d==8:b=0
    for w in range(5*d+1):
        for c in range(min(40,w)+1):
            if not allowed(d,c,w,len(add),b):continue
            if all(insertion(d,c,w,S) for r in range(1,len(add)+1)for S in combinations(add,r)):
                best=min(best,w+c)
    return (best-F[d])*60//(13-d)

def verify(p,ex):
    n=len(p)
    threshold=sum(P[d]for d in p)-378-(9 if ex else 0)
    if threshold<=60*max(0,sum(p)-27+n):return
    assert 2<=n<=3
    # Aggregate multiplicity beyond one and two is sum(two)+3*triple.
    limit=(threshold+59)//60
    for triple in range(limit//3+1 if n==3 else 1):
        for pair in product(range(limit),repeat=1 if n==2 else 3):
            raw=60*(sum(pair)+3*triple)
            if raw>=threshold or sum(p)-sum(pair)-2*triple>27-n:continue
            for i,d in enumerate(p):
                a=[];b=0
                for j,f in enumerate(p):
                    if i==j:continue
                    h=triple+pair[0 if n==2 else 3-i-j]
                    if ex and j==0:
                        if not h:a.append(f)
                        elif h<=2:b+=1
                    elif h<=1:a.append(f)
                    elif h<=3:b+=1
                raw+=fee(d,tuple(a),b)
            assert raw>=threshold,(p,ex,triple,pair,raw,threshold)

for n in range(14):
    for p in multisets(D,n):verify(p,False)
for d in range(9,13):
    for n in (1,2):
        for p in multisets(D,n):verify((d,)+p,True)

def score(d):return (13-d)*(120*d-P[d])-60*F[d]
with Path(__file__).with_name('Populations.csv').open() as inp:
    pops=[tuple(d for d,n in zip(D,row[2:])for _ in range(int(n)))
          for row in csv.reader(inp)if row[0]=='126']
assert len(pops)==49
for pop in pops:
    assert sum(pop)==252 and len(pop)==27
    budget=40*378+sum(map(score,pop))
    assert budget < 2*min(120*d-P[d]for d in pop)
    for i,j in combinations(pop,2):
        assert budget+8*9+score(i+1)+score(j+1)<score(i)+score(j)
print('All 49 populations require no internal bare edge and at most one low slack unit.')
