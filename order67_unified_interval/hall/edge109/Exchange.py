"""Order-25 exterior prices. Adapted from the round-four integration Prices110.py."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions")

# Private.md uses the trivial 40 at (8,16). Do not rely on 27 here.
CAP = {8: (17, [21]), 9: (13, [18,26,30]), 10: (8, [24,30,33,35]),
       11: (5, [22,26]), 12: (2, []), 13: (0, [])}
P = {8:30, 9:60, 10:60, 11:45, 12:-200}

@cache
def coverage(d, added=0, private=0):
    zmax, caps = CAP[d]
    values = []
    for z in range(added,zmax+1):
        reached = 42+added-z
        limit = caps[zmax-z] if zmax-z<len(caps) else d*min(5,14-d)
        values.append(3*reached-min(reached,limit-private))
    return min(values)

@cache
def pay(d, partners):
    # Each entry is (degree, bare-degree, actual intersection, blocked).
    opt = [p for p,b,h,block in partners if h<=1 and not block]
    gains = [coverage(d,sum(h==0 for p,b,h,block in partners))-coverage(d)]
    for n in range(1,min(13-d,len(opt))+1):
        for group in combinations(opt,n):
            gains.append(coverage(d+n)-coverage(d)-2*sum(13-p for p in group))
    if d in (9,10) and any(h==1 or (h==2 and b<=1) for p,b,h,block in partners):
        gains.append(coverage(d,0,1)-coverage(d))
    return F(max(30*max(gains),0 if d==8 or len(opt)!=1 else 30*(coverage(d,len(opt))-coverage(d))-18*sum(h==1 and not block for p,b,h,block in partners)),13-d)

def independent(row):
    # Enumerate pair intersections directly. Relax the triple cell.
    # Some t>=1 is possible only if every h>=1 and union at t=1 fits.
    k=len(row)
    pairs=list(combinations(range(k),2))
    D=sum(d for d,b in row)
    for hs in product(range(7), repeat=len(pairs)):
        loss=sum(hs)
        if loss>=7 or D-loss>25-k:
            continue
        triple=k==3 and min(hs)>0 and D-loss<25-k
        links=[[] for _ in row]
        ones=[[] for _ in row]
        for (i,j),h in zip(pairs,hs):
            for v,x in ((i,j),(j,i)):
                links[v].append((x,h))
                if h==1:
                    ones[x].append(v)
        choices=[]
        for x,(_,b) in enumerate(row):
            limit=len(ones[x]) if triple and b else min(b,len(ones[x]))
            choices.append([s for n in range(limit+1) for s in combinations(ones[x],n)])
        for blocked in product(*choices):
            if any(i in blocked[j] and j in blocked[i] for i,j in pairs):continue
            credit=0
            for v,(d,_) in enumerate(row):
                credit+=pay(d,tuple((*row[x],h,v in blocked[x]) for x,h in links[v]))
            yield 30*loss+credit

from pathlib import Path
import sys, csv, gzip
from collections import Counter
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'hall/edge110/round4/four_bare'))
import Pure

def check_split():
    for d in range(9,13):
        top,caps=CAP[d]
        for l,i,b,extra in [(0,0,0,1),(1,0,1,1),(2,2,0,0),(2,1,1,1),
                              (3,2,1,0),(4,2,2,0),(4,3,1,0),(5,3,1,0),(5,2,2,1)]:
            for z in range(top+1):
                q=42+extra-z
                if q+i>42:continue
                limit=caps[top-z] if top-z<len(caps) else d*min(5,14-d)
                credit=30*(q+i+max(q+i,2*q+2*i+b-l-limit)-coverage(d))
                assert credit-(15 if l<=2 else 12)*l>=72
        assert coverage(d,1)-coverage(d)==3

rates=[(66,0),(72,18),(78,30)]
def local():
    check_split()
    assert [coverage(d) for d in CAP]==[52,63,75,84,96,113]
    for d in P:
        for s in range(14-d):
            for r,L in rates:
                for b in range(d-7):
                    p=P[d]-F(L*b,13-d)
                    assert (13-d-s)*(60*d-p)+660*(d-8)-L*b+450*s<=690+30*coverage(d)
    for k in (1,2,3):
        for row in combinations_with_replacement(Pure.TYPES,k):
            for keys,cost in Pure.configurations(row):
                assert cost>=0
            if k==1:continue
            val=min(independent(row),default=210)
            for r,L in rates:
                assert val+60-sum(P[d]-F(L*b,13-d) for d,b in row)>=(r if k==3 else 0),(row,r,val)

@cache
def costs(r,coef):
    maxima=[{0:0}]
    for k in range(1,14):
        nxt={}
        for total,p in maxima[-1].items():
            for d,q in P.items():
                nxt[total+d]=max(nxt.get(total+d,-10**6),p+q)
        maxima.append(nxt)
    C={}
    for k in range(14):
        for j in range(k+1):
            def charge(D,L):
                U=25-k+j*(j>1)
                h=max(0,D-U)
                return 30*(h+max(0,D-2*U))+coef*max(0,L-2*h)
            raw=min(charge(L+R,L)+60-p-q for L,p in maxima[j].items()
                    for R,q in maxima[k-j].items())
            C[k,j]=max(raw,(60,0,0,r)[k]) if k<=3 and j<=1 else raw
            assert C[k,j]>=r*max(int(k>=3),k-2)
    return C

@cache
def dp(hist,m,c,r,slope):
    if not sum(hist):return 0 if c==0 else 10**6
    C=costs(r,15 if m==2 else 12)
    n=next(i for i,x in enumerate(hist) if x)
    h=list(hist)
    h[n]-=1
    p=5+n
    return min([10**6]+[dp(tuple(h),m,c-j,r,slope)+C[k,j]+(12 if p==5 and j==4 and m==2 else 0)-(
        r*(k-2) if slope else r*(k>=3))
        for j in range(max(0,p-m+1),min(p,c)+1) for k in range(j,j+14-p)])

def gap(key):
    E,e,D,B,u,*h=key
    m=sum(h)
    c=D-18-u
    if not m:
        assert not c
        return F(11,4)*max(23-2*B-u,15 if B<=4 else 0)-(659-22*(18+2*B)-15*u)
    return max(dp(tuple(h),m,c,r,slope)+r*((23-2*B-u) if slope else (15 if B<=4 else 0))
               +300*(m==1)-(7890-(1320-2*L)*B-450*u)
               for r,L in rates for slope in (0,1))

def run(path):
    count=Counter()
    with gzip.open(path,'rt') as f:
        print("E,e,D,aa,u,m5,m6,m7,input_Xmask,retained_Xmask,gap")
        for row in csv.reader(f):
            if row[:2]!=['18','18']:continue
            key=tuple(map(int,row[:8]))
            mask=int(row[10])
            if not mask:continue
            v=gap(key)
            count[key[3],v>0]+=1
            print(*key,mask,0 if v>0 else mask,v,sep=',')
    print(count,file=sys.stderr)

if __name__=='__main__':
    local()
    run(root/'integration/round3/v3/Hist42.csv.gz')
