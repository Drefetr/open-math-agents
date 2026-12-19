"""Sharpened comparisons after deleting pure closed neighbourhoods."""
from functools import cache
from pathlib import Path
from math import gcd
import json
# Last propagation of Order67LowerOverlap.py. The T10 row ends at 49.
T10 = dict(enumerate((35,40,45,50,56,62,68,75,83,92,101,110,119,128,138,149,159,170,182,195,209,222,237),27))
T11 = dict(enumerate((93,100,109,119,128,139,149,159,170,180,191,203,216,229,241,255,269,283,299,316),39))
T12 = dict(enumerate((190,201,213,225,237),52))
unit = 1000
rates = (0,30,60,100,125,150,175,200,225,250,300,400)
grid = (0,50,75,100,115,125,140,150,165,175,190,200,220,250,300,350)
scale=10**12

@cache
def tangent(n,k,beta):
    assert 39<=n<=55 and 0<=k<=n
    f={i:2*(i*i+T10[n-1-i])-n*i for i in range(12) if n-1-i<=49}
    slopes={f[i]-f[i+1] for i in f if i+1 in f and f[i]>f[i+1]}
    best=unit*T11[n]
    for v in slopes:
        u=v*(unit+2*beta)
        c=min(unit*y+u*i for i,y in f.items())
        d=min(unit*(y+v*i) for i,y in f.items())
        best=max(best,(k*c+(n-k)*d)//(2*v))
    h=gcd(unit,beta)
    return h*(-(-best//h))

@cache
def profiles(n,k):
    assert n in T12 and 22<=k<=31
    cols=[]
    for J in (0,1):
        for d in range(13):
            for p in range(d+1):
                t=d-p
                if J and t>8:continue
                row=[t if J else -p]
                for beta in rates:
                    v=tangent(n-1-d,k-J-p,beta)
                    for side in (0,1):
                        z=k if side else n-k
                        q=p if side else t
                        row.append(unit*(z*d-2*q*d)+2*beta*(z*J*d-q*(p+J*d))-(2*v if J==side else 0))
                cols.append((J,d,row))
    return cols

def check(n,k,beta,weights):
    assert len(weights)==1+2*len(rates) and min(weights[1:])>=0
    assert all(type(w)==int for w in weights)
    alpha=[None,None]
    for J,d,col in profiles(n,k):
        a=(unit//2+beta*J)*d*scale-sum(c*p for c,p in zip(col,weights,strict=True))
        if alpha[J] is None or a<alpha[J]:alpha[J]=a
    bound=-(-((n-k)*alpha[0]+k*alpha[1])//scale)
    return max(bound,unit*T12[n])

@cache
def data():
    return json.loads(Path(__file__).with_name('Add.json').read_text())

@cache
def rounded(n,k):
    key=str(100*n+k)
    bounds={b:check(n,k,b,w) for b,w in zip(grid,data()[key],strict=True)}
    limits={p:max(-(-(h-b*p)//unit) for b,h in bounds.items()) for p in range(12*k+1)}
    return {b:min(unit*e+b*p for p,e in limits.items()) for b in grid}

def append(rows,m,U,V,betas=(0,75,100,125,150,175,200,250)):
    a=30+m
    assert m in (0,1)
    for tag,f in rows:
        v=next((k[1] for k in f if type(k)==tuple and k[0]=='supply'),None)
        if 'tri' in f:continue
        if f.get('Y'):
            _,b,p=next(k for k in f if type(k)==tuple and k[0]=='diam')
            if b<10:continue
            n=66-b
            k=a-p
            for beta in betas:
                low=4*rounded(n,k)[beta]
                if p<=m:
                    # One further deletion of a common active of live marked degree >=9.
                    low=min(low,4*rounded(n-1,k-1)[beta]+18*(unit+2*beta))
                f['px',b,p,beta]=unit*U+2*beta*V-low
        elif v:
            _,d,p=next(k for k in f if type(k)==tuple and k[0]=='s')
            if d<10:continue
            kind,b,h,R=v
            for beta in betas:
                f['px',d,p,beta]=-2*unit*(2*b+h)-4*beta*(b+h+R)
        elif any(type(k)==tuple and k[0]=='link' for k in f):
            links=[(i,j) for typ,i,j in (k for k in f if type(k)==tuple and k[0]=='link')]
            if len(links)==1:links=2*links
            for (d,p),(u,q) in (links,links[::-1]):
                if d<10:continue
                for beta in betas:
                    key='px',d,p,beta
                    f[key]=f.get(key,0)-4*unit*u-4*beta*q

if __name__=='__main__':
    for n in range(52,57):
        for k in range(23,32):rounded(n,k)
