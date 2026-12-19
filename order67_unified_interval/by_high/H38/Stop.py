"""Exact edge and active prices, with the two possible stopping rules."""
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'active_contacts/round5'))
from Single import TYPES,F12


def brace(L):
    return '{'+','.join(map(str,L))+'}'


def generate():
    prices=json.loads(Path(__file__).with_name('Prices.json').read_text())
    assert len(TYPES)==60
    out=['const int F12[]='+brace(F12)+';', 'const vector<Price38> prices38={']
    for a,j,S,V,data in prices:
        assert (a,j) in ((28,0),(29,0),(29,1)) and len(data)==60
        n=a-j
        rows=[(d,p,*v) for (d,p),v in zip(TYPES,data)]
        for d,p,l,z,b,g in rows:
            assert all(type(x)==int and abs(x)<2*10**8 for x in (S,V,l,z,b,g))
            assert l>=0 and z>=0
            if d==p:
                continue
            for h,t,k,y,c,_ in rows:
                if h>t:
                    assert (b+c+z*t+y*p)*n<=l*(2*n*h-2*t*(p==j))+k*(2*n*d-2*p*(t==j))
        def cost(k,s):
            loss=max(g-l*(18-k-2*s) for _,p,l,_,_,g in rows if p)
            return (5-k-s)*max(0,loss)-V*k
        U=max(cost(k,0) for k in range(6))
        L=max((cost(k,s)-U+s-1)//s for k in range(5) for s in range(1,6-k))
        assert all(cost(k,s)<=U+s*L for k in range(6) for s in range(6-k))
        q=min(r[2] for r in rows)
        assert all(abs(x)<10**11 for x in (U,L))
        out.append(brace([a,j,S,V,U,L,q,brace(map(brace,rows))])+',')
    return '\n'.join(out)+'\n};'


def audit(path):
    """Rebuild every specialised C++ margin with exact integer arithmetic."""
    from functools import cache
    prices=json.loads(Path(__file__).with_name('Prices.json').read_text())
    @cache
    def info(idx):
        a,j,S,V,data=prices[idx]
        rows=[(d,p,*v) for (d,p),v in zip(TYPES,data)]
        loss={}
        for k in range(6):
            for s in range(6-k):
                correction=[(5-k-s)*(g-l*(18-k-2*s)) for d,p,l,z,b,g in rows if p]
                loss[k,s]=max([0]+correction)-k*V
        U=max(cost for (k,s),cost in loss.items() if s==0)
        L=max(-((U-cost)//s) for (k,s),cost in loss.items() if s)
        return a,j,S,V,U,L,min(v[0] for v in data),rows

    @cache
    def outside(idx,m,c):
        a,j,S,V,U,L,q,rows=info(idx)
        n=a-j
        cost=0
        for mixed,count in [(False,29-a),(True,m)]:
            if not count:
                continue
            choices=[]
            for d in range(6,14):
                for bare in range(d-4):
                    if (bare>=6)!=mixed or c and d-bare!=c:
                        continue
                    w=d+bare
                    for t in range(bare+1):
                        gain=max([0]+[(b+z*(d-t))*n-l*(n*w-(w-2*t)*(p==j))
                                      for r,p,l,z,b,_ in rows if r>p])
                        choices.append(2*t*gain-n*q*(38-m)*(18+3*mixed-w))
            if not choices:
                return -10**15
            cost+=count*max(choices)
        return cost

    @cache
    def roots(idx,m,x,B,w):
        a,j,S,V,U,L,q,rows=info(idx)
        n=a-j
        caps=[a]*4+[24+B,18+max(min(B,1),B-1),
                     14+max(int(B>=3),B-3),12+max(0,B-3),
                     9+max(int(B>0),B-3),7+B,4+B,3+B,1+B,0]
        active=18*a-w-36*j
        Y=1206-w+2*x+3*m
        R=[10**18]*5
        for d,p,l,z,b,g in rows:
            t=d-p
            F=4*F12[25-d-int(p<=j)]+18*int(p<j)
            need=a-min(caps[t],p*(14-t))
            value=n*l*(F-Y)+2*l*active*(p==j)
            value+=2*n*(b*t+g*p+z*need+min(0,d-9)*(-q)*(38-m)-max(0,d-9)*S)
            k=max(d-9,0)
            R[k]=min(R[k],value)
        return R

    count=0
    with path.open() as f:
        for line in f:
            a,j,e,c,u,m,x,B,*forms=map(int,line.split())
            found=[]
            for i,price in enumerate(prices):
                if price[:2]!=[a,j]:
                    continue
                _,_,S,V,U,L,q,_=info(i)
                R=roots(i,m,x,B,e+c+2*u)
                base=x*S-a*U-(e+c)*V-u*L
                if m==0 and a==29 and (x-u)%2==0:
                    base+=38*q
                pen=outside(i,m,c if 29-a+m==1 else 0)
                found.extend([(38-m)*R[0]+2*(a-j)*base-pen]+[v-R[0] for v in R[1:]])
            assert forms==found and len(found)==20
            count+=1
    print('audited stopping keys',count)
    assert count>0
