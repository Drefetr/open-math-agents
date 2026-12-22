"""Independent mixed-degree optimisation and row audit. Pass the folder
containing p2 and p3 (from Recursion110.cpp) and a destination for the CSV."""
import csv
import gzip
import sys
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
from Prices110 import costs,base

ROOT=Path(__file__).resolve().parents[2]
C=costs()
RATES=((0,78),(78,0),(36,42),(0,0),(60,18),(72,6))
INF=float('inf')  # unreachable state only. All finite arithmetic is integral.
assert [C[4,j] for j in range(5)]==[270,270,210,216,318]
assert min(C[k,j]-base(k) for k,j in C)==C[6,6]-base(6)==-180
assert all(C[k,0]>=s*(k-2)+t*(k>2) for k in range(14) for s,t in RATES)

def profiles(directory):
    for B,n in [(2,9),(3,313)]:
        lines=(directory/f'p{B}').read_text().splitlines()
        assert len(lines)==len(set(lines))==n
        for line in lines:
            label,H,*p=line.split()
            assert label=='H'
            H=int(H)
            p=tuple(map(int,p))
            assert len(p)==5 and min(p)>=0 and sum(p)==42 and sum(i*a for i,a in enumerate(p))==H
            assert H<=105-2*B and p[4]+105-2*B-H<=(1 if B==2 else 6)
            if sum(p[:3])==27 and p[0]+p[1]>=6:
                continue
            for u in range(106-2*B-H):
                R=105-2*B-u-H
                if R and not p[4]:
                    continue
                yield B,u,p[4],R,sum(a*base(k) for k,a in enumerate(p))+240*R

@cache
def choices(p,m):
    return tuple((j+b,j) for q in range(min(p+1,m)) for b in range(14-p)
                 for j in [p-q])

@cache
def mixed(seq,m,c,rate,L=0,R=0):
    # Top down. L and R are capacities, with no fixed cutoff.
    if not seq:
        return 0 if not c else INF
    if c<0 or c>sum(seq):
        return INF
    ans=INF
    for k,j in choices(seq[0],m):
        if j>c:
            continue
        if rate is None:
            used=int(k>3)
            spill=max(k-4,0)
            if used>L or spill>R:
                continue
            v=C[k,j]-base(k)+mixed(seq[1:],m,c-j,None,L-used,R-spill)
        else:
            s,t=rate
            v=C[k,j]-s*(k-2)-t*(k>2)+mixed(seq[1:],m,c-j,rate)
        ans=min(v,ans)
    return ans

def verify(directory,output):
    prices={}
    for B,u,L,R,price in profiles(directory):
        key=B,u,L,R
        prices[key]=min(prices.get(key,INF),price)
    inputpath=ROOT/'integration/round3/v3/Hist42.csv.gz'
    assert sha256(inputpath.read_bytes()).hexdigest()=='ed1c436b3649ae49edae91e0380a3103f0c35b87e6e5ab95cb329c77f44ffd1c'
    with gzip.open(inputpath,'rt') as f:
        r=csv.reader(f)
        header=next(r)
        assert header=='E e D aa u m5 m6 m7 Xmin Xmax Xmask'.split()
        rows=[tuple(map(int,line)) for line in r if line[1]=='20']
    stages=Counter()
    survivors=[]
    for row in rows:
        E,e,D,B,u,f,g,h,lo,hi,bits=row
        assert E<=e==20 and 0<=B<=5 and bits>0
        seq=(7,)*h+(6,)*g+(5,)*f
        m=len(seq)
        K=105-u-2*B
        c=D-20-u
        assert c>=0
        cap=6570-1218*B-450*u
        if (B==2 and K<100) or (B<=3 and cap<1170+max(0,102*c-168*m)):
            stages['saturation']+=1
            continue
        general=max(mixed(seq,m,c,rate)+rate[0]*(K-84)+rate[1]*15*(B<=3) for rate in RATES)
        if general>cap:
            stages['rates']+=1
            continue
        if B in (2,3):
            # No c<=3m+L+R pruning needed. It follows from the capacities.
            value=min((price+mixed(seq,m,c,None,L,R)
                       for (b,deficit,L,R),price in prices.items()
                       if (b,deficit)==(B,u)),default=INF)
            if value>cap:
                stages['profiles']+=1
                continue
        stages['retain']+=1
        survivors.append(row)
    print('sequential 110 tests',dict(sorted(stages.items())))
    assert len(rows)-stages['saturation']==1258 and len(survivors)==588
    assert sum(v[-1].bit_count() for v in survivors)==16119
    assert len(set((v[0],v[2]) for v in survivors))==78
    assert len(set(v[2:8] for v in survivors))==196
    with output.open('w',newline='') as file:
        writer=csv.writer(file,lineterminator='\n')
        writer.writerows([header,*survivors])
    assert output.read_bytes()==(ROOT/'hall/edge110/Survivors.csv').read_bytes()
    print('survivors SHA256',sha256(output.read_bytes()).hexdigest())

if __name__=='__main__':
    verify(*map(Path,sys.argv[1:]))
