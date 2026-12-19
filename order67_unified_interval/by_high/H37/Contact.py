"""Verify the H=37 incidence prices from Contact.md using integer arithmetic."""
if not __debug__:
    raise RuntimeError('Enable assertions')
from pathlib import Path
import sys,gzip,csv
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'inactive_recurrence/round5'))
from System import table
from Placement import profiles
from functools import cache
from collections import defaultdict

def read():
    with gzip.open(Path(__file__).with_name('Round17.csv.gz'),'rt') as f:
        return {tuple(map(int,r[:6])):int(r[6]) for r in list(csv.reader(f))[1:] if r[0]=='37'}

def model(r,m):
    n=30+m
    a=30-r
    B=({27:40,28:46,29:50,30:56}[a]-{27:34,28:18,29:20,30:20}[a])//2+5*r+8*m
    rows,eq=table(m,r,1502,B,37)
    ans=[]
    for v,d in rows:
        kind=v[0]
        c={k:w for k,w in d.items() if k not in ('phi','strict','upper','B') and not (type(k)==tuple and k[0]=='sh')}
        if kind in ('A','I','M'):
            _,b,h,R=v
            lost=min(4*h-8 if kind=='A' else 4*h-10,3*h+h%2) if h<=10 else 4*h-(8 if kind=='A' else 10)
            c['angle']=c.get('rank',0)+3*h-lost
            c['cap2']=c.get('cap',0)+3*h-lost
            c['inc']=c.get('rank',0)+h*(min(2,R)-(b+h==13))
            c['bAA']=-R if kind=='A' else R
        if kind=='Y':
            _,b,p=v
            c['inc']=c.get('rank',0)
            c['cap2']=c.get('cap',0)
            if b>=10:c['needM',b,p]=-max(0,b+p-17)
            c['diam',b,p]=-(n-p)
            c['one',b,p]=4*(n-p)
            if b!=12:
                c['zeroP',b,p]=min(n-p,{10:17,11:8,13:0}.get(b,n)) if p else 0
        if kind=='full':
            _,b,p,z,k=v
            c['zeroP',b,p]=z if p and z<3 else 0
        if kind=='cost':
            _,b,p=v
            c['inc']=-1
            c['one',b,p]=1
            ans.append((('repair',b,p),{'inc':1,('one',b,p):-2,('zeroP',b,p):-1}))
        if kind=='C':
            _,b,p,k,u,h,R=v
            c['diam',b,p]=R+h
            c['one',b,p]=-2*(R+h)
            if b>=10 and k=='M':c['needM',b,p]=1
        if kind=='edge':
            _,b,p,j,k=v
            for B0,P,t in ((b,p,k),(j,k,p)):
                c['diam',B0,P]=c.get(('diam',B0,P),0)+t
                c['one',B0,P]=c.get(('one',B0,P),0)-2*t
        ans.append((v,c))
    rhs=dict(A=a,I=r,M=m,Y=37-m,bAA=-{27:40,28:46,29:50,30:56}[a])
    labels=sorted(eq,key=str)+sorted((set(rhs)|set().union(*(set(c) for v,c in ans)))-eq-{'width'},key=str)
    return ans,rhs,labels,len(eq)

import json
here=Path(__file__).resolve().parent
knobs=('e','D','x','S','T','u','ext','bAA')

@cache
def positions(r,m,c):
    return sorted({(s,t) for s,t,*_ in profiles(r,m,c)})

def domain(hist):
    boxes=defaultdict(set)
    for key,mask in hist.items():
        H,a,E,D,e,j=key
        assert e>={27:34,28:18,29:20,30:20}[a] and e<=D
        assert H==37 and 27<=a<=30 and mask>0 and not mask%(1<<81)
        r=30-a
        boxes[r].add((e,D,mask))
    out={}
    for r,st in sorted(boxes.items()):
        for m in range(17):
            cases=set()
            for e,D,mask in st:
                for c in range(D-e+1):
                    ps=positions(r,m,c)
                    if not ps:continue
                    for x in range(81,min(mask.bit_length(),4*(37-m)+1)):
                        if mask>>x&1:
                            for s,t in ps:cases.add((e+c,D,x,s,t,D-e-c,e+c+s+t,e))
            if cases:out[r,m]=sorted(cases)
    return out

def system(g):
    rows,rhs,labels,cut=model(*g)
    eq=set(labels[:cut])|set(knobs[:-1])
    other=(set(labels)-eq)|{'bAA'}
    labels=sorted(eq,key=str)+sorted(other,key=str)
    columns=[{k:w for k,w in c.items() if k!='width'} for v,c in rows]
    return columns,labels,len(eq),rhs

def checked(sys,p):
    columns,labels,neq,rhs=sys
    assert len(labels)==len(p) and all(type(w)==int for w in p)
    assert max(p[neq:])<=0
    w=dict(zip(labels,p))
    loss=max(0,-min(sum(w[k]*z for k,z in c.items()) for c in columns))
    return (sum(w[k]*z for k,z in rhs.items())+20000*loss,*(w[k] for k in knobs))

def allowed(g,points,prices):
    sys=system(g)
    keep=set(points)
    for p in prices:
        base,*coefs=checked(sys,p)
        keep={pt for pt in keep if base+sum(x*y for x,y in zip(coefs,pt))>=0}
    return keep

def verify(hist,file='Contact.json.gz'):
    scores=json.loads(gzip.decompress((here/file).read_bytes()))
    prices={tuple(g):p for g,p in scores}
    assert len(prices)==len(scores)
    after=defaultdict(int)
    cases=domain(hist)
    assert set(prices)==set(cases)
    for (r,m),points in cases.items():
        for ec,D,x,s,t,u,ext,e in allowed((r,m),points,prices[r,m]):
            after[30-r,e,D]|=1<<x
    return {k:v&after[k[1],k[4],k[3]] for k,v in hist.items()}


if __name__=='__main__':
    keep=verify(read())
    print('Contact',sum(bool(m) for m in keep.values()),sum(m.bit_count() for m in keep.values()))
