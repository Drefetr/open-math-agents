"""Exact additive projections of the inactive transition at small marked cuts."""
from functools import cache
import csv
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Enable assertions")

PATTERNS={0:[()], **{m:[(m,)] for m in range(5,12)}}
PATTERNS[9]+=[(6,5)]
PATTERNS[10]+=[(7,5),(5,5),(6,6)]
PATTERNS[11]+=[(8,5),(6,5),(7,6)]
theta=[0]*10+[6,16,30,44]
def score(b,h):
    u=2*b+h
    return 29*u-(theta[u//2]+theta[(u+1)//2])//2

def merge(R,key,v):
    if key in R:
        R[key]=tuple(map(max,R[key],v))
    else:
        R[key]=v

def atoms(h,old):
    for b0 in (range(6,14-h) if old else range(6)):
        for h0 in range(h,14-b0):
            if h0==1:continue
            for p in range(h0-h+1):
                n=h0-h-p
                if not h and p>n and (n<=1 or h0<=4):continue
                b=b0+p
                for b1 in range(max(b,6-h),14-h):
                    yield b0,h0,p,n,b1,h,b1-b

@cache
def one(h):
    R={}
    for old in ([0,1] if h else [0]):
        for b0,h0,p,n,b1,h,j in atoms(h,old):
            b=b0+p
            q=score(b,h)-44*max(0,b1-9)-534*old
            key=1-old,int(b1<6),max(0,5-b0),max(0,5-b1)
            pure=int(not h)
            # All costs except the adjusted score are minimized.
            z=int(not h and b==11)
            v=q,-pure*(13-b),-p,-n,-j,-(p+j),-(13-b-h),-(13-b1-h),q-4*z+4*n*int(h>0)
            merge(R,key,v)
    return R

def add(A,B):
    R={}
    for k,v in A.items():
        for l,w in B.items():
            merge(R,tuple(x+y for x,y in zip(k,l)),tuple(x+y for x,y in zip(v,w)))
    return R

@cache
def pool(hs):
    if not hs:return {(0,0,0,0):(0,)*9}
    return add(pool(hs[:-1]),one(hs[-1]))

@cache
def table(a,m):
    assert 25<=a<=34
    R={}
    for hs in PATTERNS[m]:
        for k,v in pool(hs).items():
            if k[0]>34-a:continue
            for l,w in pool((0,)*(34-a-k[0])).items():
                key=67-a-k[1],k[2]+l[2],k[3]
                merge(R,key,tuple(x+y for x,y in zip(v,w)))
    return {k:(v[0],)+tuple(-x for x in v[1:-1])+(v[-1],) for k,v in R.items()}

def X_floor(a,m,H,t0,t1,D,e,L):
    v=table(a,m)[H,t0,t1]
    C=min(v[0],v[-1]+4*(D-e-m))
    return (29*1336-L-522*a+29*(2*D-e-m)-534*33-C+43)//44

def main():
    assert max(score(b,0)-44*max(0,b-9) for b in range(6,14))==534
    assert all(b0+p<=11 for b0,h0,p,n,b1,h,j in atoms(0,0))
    rows=[]
    for a in range(25,35):
        for m in PATTERNS:
            for (H,t0,t1),v in sorted(table(a,m).items()):
                r=67-a-H
                assert 0<=r<=2 and 0<=t1<=t0
                assert m!=8 or r==1
                assert v[1]>=2*max(0,34-a-max(map(len,PATTERNS[m])))
                assert v[5]>=H-33+t0-t1
                assert v[7]>=8*r+t1-(m+2)
                rows.append((a,m,H,t0,t1,*v))
    print('Aggregate transition keys',len(rows))
    print('m, possible r, max score when a=25 t0=t1=0')
    for m in PATTERNS:
        print(m,{42-H:c[0] for (H,i,j),c in table(25,m).items() if i==j==0})
    if '--write' in sys.argv:
        with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
            out=csv.writer(f,lineterminator='\n')
            out.writerow('a m H t0 t1 score pure_slack positives negatives insertions bare_gain signed_slack final_slack chord_score'.split())
            out.writerows(rows)
if __name__=='__main__':
    main()
