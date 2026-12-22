"""The joint charged comparison, evaluated before either completion."""
from functools import cache
from pathlib import Path
import sys
import numpy as np
import Residual as R
from Mixed import xrequirements
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'round3'))
import Joint as J

if not __debug__:
    raise RuntimeError("Enable assertions")

RATE=175
S=R.S
GAIN=110
PENALTY=585
NEG=-10**12


def price(a):
    m=S*(67-a)
    return 90+(8*RATE*(a-1)*(5*a-20)+m//2)//m


def splits(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in splits(total-i,n-1):
                yield (i,*tail)


@cache
def active_prices(a):
    # One original budget of five. Coordinates are shared, even at vertices
    # released by reversing AA or AO edits. Slopes are certified below.
    C=R._costs(a,RATE)
    columns={}
    for k,j,s,i,l,q,v,r,_ in splits(5,9):
        def one(u,p):
            return C[k,j,u,p]-2*S*(2*u+j)*(5-k-j-u-p)
        columns[k,j,s,i,l,q,v,r]=one(s+l+v,r+i)+one(s+i+q,r+l)
    base=columns[(0,)*8]
    coefs=[]
    for t in range(8):
        coefs.append(min((value-base-sum(m*w for m,w in zip(coefs,col)))//col[t]
                         for col,value in columns.items() if col[t] and not any(col[t+1:])))
    assert all(base+sum(m*w for m,w in zip(coefs,col))<=value for col,value in columns.items())
    return base,tuple(coefs)


@cache
def active(a,e,c,n,u0,i,l,q,v,z):
    # u0 is original degree slack, i,l are the numbers of +/- internal edits.
    d=e+c+u0+2*l+v
    t=e+c+u0+2*i+q
    nz=13 if a==26 else 8
    def old(h,b):
        K=2*h-e-c
        return (-(a-1)*(84*a+58*K)-58*(8*a+e)-232*b
                -price(a)*(5*a-h-2*b)+nz*PENALTY
                -4*(h-e-c)*(67-a-n-nz))
    base,coefs=active_prices(a)
    debit=base*a+sum(x*y for x,y in zip(coefs,(e,c,u0,2*i,2*l,q,v,2*z)))
    return S*(old(d,z+i)+old(t,z+l)+GAIN*(q+v))-debit


@cache
def side(a,e,c,h,j,b):
    # Payment from the exterior P^2 terms in the active-root residuals.
    def squares(p,r):
        return (p+r//2)**2+(p+(r+1)//2)**2
    out=[]
    for p,value in enumerate(J.profile(a,e+c,h,j,b)):
        if not h and b>=10 and p>17-b:
            continue
        sq=(a-p-j)*squares(p,j)
        if p:sq+=p*squares(p-1,j)
        if j:sq+=j*squares(p,j-1)
        if not h:
            value-=R.pure(a,e,b,p)+PENALTY*(p==0)
        out.append(S*(value+price(a)*p)-2*RATE*sq)
    return tuple(out)


@cache
def column(a,e,c,h,j,b,x,y):
    # Same b, same original contact count r. Additional contacts are
    # charged individually, with the global refund made exactly once.
    return max((L+M-S*GAIN*(p+q-2*r),r,p,q)
               for p,L in enumerate(side(a,e,c,h,j,x))
               for q,M in enumerate(side(a,e,c,h,j,y))
               for r in (min(b,p,q),) if p-r<=x-b and q-r<=y-b)


@cache
def options(a,e,c,low):
    tab={}
    for b,x,y in J.atoms(0,low,0,0):
        value,r,p,q=column(a,e,c,0,0,b,x,y)
        key=max(0,5-b),max(0,x-9),max(0,y-9)
        tab[key]=max(tab.get(key,(NEG,)),(value,b,x,y,r,p,q))
    if low:
        # At fixed original low deficit a zero-excess atom dominates.
        assert all(tab[t,0,0][0]>=v[0] for (t,_,_),v in tab.items())
    return tab


@cache
def lows(a,e,c,count):
    if not count:return (0,)
    tab=options(a,e,c,1)
    old=lows(a,e,c,count-1)
    return tuple(max(old[t-i]+tab[i,0,0][0] for i in range(6) if 0<=t-i<len(old))
                 for t in range(5*count+1))


def step(prev,opts):
    n=prev.shape[0]
    dest=np.full((n+4,n+4),NEG,dtype=np.int64)
    for (_,i,j),data in opts.items():
        value=data[0]
        assert abs(value)<10**9
        sub=dest[i:i+n,j:j+n]
        np.maximum(sub,prev+value,out=sub)
    return dest


@cache
def highs(a,e,c):
    # Exact pre-completion pure X on both sides, then prefix maxima.
    opts=options(a,e,c,0)
    assert (0,0,0) in opts
    out={}
    prev=np.zeros((1,1),dtype=np.int64)
    for k in range(1,34):
        prev=step(prev,opts)
        if k>=31:
            out[k]=np.maximum.accumulate(np.maximum.accumulate(prev,axis=0),axis=1)
    return out


@cache
def mixed(a,e,c,n,req,old,left,right):
    # Labelled mixed positions in the order of Joint.pattern.
    # Key is (original deficit, exact final deficits). Each value is an
    # upper score achieved by a joint column for this projected signature.
    pool={(0,0,0):0}
    for k,h in enumerate(J.pattern(c,n)):
        j=h-(n==2)
        l,r=left>>k&1,right>>k&1
        slots={}
        for b,x,y in J.atoms(h,old>>k&1,l,r):
            if x-b<req[0] or y-b<req[1] or x+y-2*b<req[2]:continue
            # Diameter two only in the completed graph.
            floor=max(6-h,(66-a-4*c+12)//13 if n==1 else (2,1)[k])
            cost=column(a,e,c,h,j,b,x,y)[0]
            for L in range(1+l*(5-max(x,floor))):
                for M in range(1+r*(5-max(y,floor))):
                    key=max(0,5-b),L,M
                    slots[key]=max(slots.get(key,NEG),cost)
        new={}
        for (s,L,M),value in pool.items():
            for (t,l1,r1),cost in slots.items():
                key=s+t,L+l1,M+r1
                new[key]=max(new.get(key,NEG),cost+value)
        pool=new
    count=old.bit_count()
    low=lows(a,e,c,34-a-count)
    tables={}
    for (s,L,M),value in pool.items():
        for i,cost in enumerate(low):
            row=tables.setdefault(i+s,{})
            row[L,M]=max(row.get((L,M),NEG),value+cost)
    return tables
