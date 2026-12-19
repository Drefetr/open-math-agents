"""Read fixed inputs, check supporting prices by integer arithmetic."""
from pathlib import Path
import csv, gzip, hashlib, io, json
from functools import cache
from System import table
from Peeling import floor as mark
from High import SOURCE,DIGEST,HERE

if not __debug__:
    raise SystemExit('Enable Python assertions')

scale=10**8
root=HERE.parents[1]
masks=HERE/'Baseline.csv.gz'

@cache
def domain():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    assert hashlib.sha256(gzip.decompress(masks.read_bytes())).hexdigest()=='117376243485228574484007c49860a412471ba80af197400e031095030b6cb6'
    with gzip.open(SOURCE,'rt') as file:
        rows=[tuple(map(int,row)) for row in list(csv.reader(file))[1:] if row[0]=='34']
    with gzip.open(masks,'rt') as file:
        hist={tuple(map(int,row[:6])):tuple(map(int,row[6:8])) for row in list(csv.reader(file))[1:] if row[0]=='34'}
    assert set(hist)=={row[:6] for row in rows}
    for row in rows:
        before,after=hist[row[:6]]
        assert after==(0 if row[1:3]==(25,16) else before)
        assert row[6:]==((before&-before).bit_length()-1,before.bit_length()-1,(before>>67)%16384)
    return hist

def groups():
    for r in range(9):
        for m in range(14):
            for j in (1,2):
                g=(r,m,j)
                if keys(g):yield g

@cache
def cut(r,m):
    n=r+m
    return next(c for c in range(13*n+1) if mark(n,r,c)<=2*(c+n*n//3))

@cache
def keys(g):
    r,m,j=g
    c=cut(r,m)
    return [(k,v) for k,(_,v) in domain().items() if v and k[1]==33-r and k[5]==j
            and k[2]<44 and k[3]-k[4]>=c and v%(1<<(4*(34-m)+1))]

def params(g,subset=None):
    r,m,j=g
    group=keys(g) if subset is None else subset
    emin=min(k[4] for k,v in group)
    x=min((v&-v).bit_length()-1 for k,v in group)
    c=cut(r,m)
    extra=min(k[4]+mark(r+m,r,k[3]-k[4]) for k,v in group)
    return dict(e=emin+c,ext=extra,x=x,rank=6,D=min(k[3] for k,v in group))

def system(g,U,B,pars,H=34):
    r,m,j=g
    rows,eq=table(m,r,U,B,H)
    rhs=dict(pars,A=67-H-r,I=r,M=m,Y=H-m,upper=-U,B=-2*B,strict=-200000)
    if j==2:
        for _,c in rows:
            for k in list(c):
                if k=='phi' or type(k)==tuple and k[0]=='sh':del c[k]
        rhs['rank']=0
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(c) for v,c in rows))-eq-{'width'},key=str)
    return rows,rhs,labels,len(eq)

def verify(sys,price,target='width'):
    rows,rhs,labels,s=sys
    assert len(labels)==len(price) and all(type(v)==int for v in price)
    assert max(price[s:])<=0
    vals=dict(zip(labels,price))
    loss=0
    for name,col in rows:
        goal=col.get('width',0) if target=='width' else -col.get(target,0)
        diff=scale*goal-sum(vals.get(k,0)*v for k,v in col.items())
        loss=max(loss,diff)
    # At most 67 vertices, 435 edges, 35 root options and 2*35*13*13
    # units of clipped loss. Never round a column surplus in our favour.
    return (sum(vals[k]*v for k,v in rhs.items())+13000*loss)//scale
