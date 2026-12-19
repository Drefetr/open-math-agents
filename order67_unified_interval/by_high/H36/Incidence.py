"""One shared placement in the original reduced host and on the terminal remainder."""
from pathlib import Path
import csv,gzip,sys
from functools import cache
from hashlib import sha256
from collections import defaultdict
from Terminal import T12,append
from Roots import charges
from boundary import deleted, boundary_tables, allows_st
here=Path(__file__).resolve().parent
source=here.parents[1]
sys.path.insert(0,str(source/'inactive_recurrence/round5'))
from System import table, floor
from Placement import profiles
from deletion_rows import F12
assert tuple(T12.values())==F12
if not __debug__: raise RuntimeError("enable assertions")

@cache
def hist():
    from Inputs import check
    path=check()
    rows=list(csv.reader(gzip.open(path,'rt')))
    assert rows[0]==['H','a','E','D','e','j','Xmask','Xmin','Xmax','near']
    data={}
    for row in rows[1:]:
        H,*k,x,l,h,n=map(int,row)
        if H!=36:continue
        assert (l,h,n)==extrema(x) and tuple(k) not in data
        data[tuple(k)]=x
    assert len(data)==1687
    return data

def extrema(x):
    return ((x&-x).bit_length()-1,x.bit_length()-1,(x>>67)&16383)

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def orders(a,E,f28=18):
    return tuple(n for n,f in [(27,34),(28,f28),(29,20),(30,20),(31,20)]
                 if n<=a and f+8*(a-n)-2*((a-n)**2//3)<=E)

@cache
def st(r,m,c):
    return tuple(sorted({(S,T) for S,T,*_ in profiles(r,m,c)} & set(boundary_tables(r,m,c))))

def cases(k,X):
    a,E,D,e,j=k
    for m in range(37-(X+3)//4):
        for c in range(D-e+1):
            for S,T in st(31-a,m,c):
                if allows_st(*k,X,m,c,S,T):
                    yield m,c,S,T

def params(k,X,m,c,S,T):
    a,E,D,e,j=k
    r=31-a
    wa=18*a-2*D+e+c
    L=deleted(a,j,wa)
    par=(13*a-(D-e-c)+min(S+5*r,13*r)+13*m+9*(36-m)+X)%2
    W=wa+min(10*r+S,26*r-S)+26*m-T+18*(36-m)+2*X-2*par
    return dict(D=D,e=e+c,x=X,S=S,T=T,delCost=2*L,first=L,upper=-W)

def basis(a,m,j,hit,U,B):
    """hit actives suffice to kill every witness. U and B are upper bounds."""
    r=31-a
    n=31+m
    rows,eq=table(m,r,U,B,36)
    eq.update(['e','D','S','T','x'])
    rhs=dict(A=a,I=r,Y=36-m,M=m,B=-2*B,upper=-U)
    for v,d in rows:
        kind=v[0]
        d.pop('strict',None)
        if hit>1:d.pop('phi',None)
        if kind=='Y':
            _,b,p=v
            z={10:17,11:8,12:3,13:0}.get(b,n-p) if p else 0
            d['inc']=d.get('rank',0)+z
            d['needM',b,p]=-max(0,b+p-17) if b>=10 else 0
        elif kind=='C':
            _,b,p,K,u,h,R=v
            if b>=10 and K=='M':d['needM',b,p]=1
            d['local',K,u,h,R]=2*(b-1)
        elif kind in ('A','I','M'):
            _,b,h,R=v
            d['inc']=d.get('rank',0)+h*int(R>0)-h*int(b+h==13)
            d['local',kind,b,h,R]=(8*R+6*min(m,R)+17*h+3*min(m,h-8 if kind=='A' else h)
                                    -2*(max(h,10) if kind=='A' else h)-floor(b,h,8 if kind=='A' else 0))
        elif kind=='cost':
            d['inc']=-1
    charges(rows,a,m,hit,U)
    rhs.update(append(rows,eq,m,j))
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(d) for _,d in rows))-eq-{'width'},key=str)
    return rows,labels,len(eq),rhs
