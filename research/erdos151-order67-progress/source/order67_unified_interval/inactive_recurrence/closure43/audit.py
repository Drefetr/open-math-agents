"""Second pass over the projections. No imports from generators."""
import csv
from collections import Counter,defaultdict
from pathlib import Path
HERE=Path(__file__).resolve().parent
if not __debug__:raise SystemExit('Enable assertions')

def data(name):
    with (HERE/(name+'.csv')).open() as f:
        yield from (list(map(int,row)) for row in list(csv.reader(f))[1:])

def summaries(name):
    table=set()
    with (HERE/(name+'.csv')).open() as f:
        for row in list(csv.reader(f))[1:]:
            H,a,E,e,count=map(int,row[:-1])
            assert H+a==67
            ds=set()
            for token in row[-1].split():
                ends=list(map(int,token.split('-')))
                ds.update(range(ends[0],ends[-1]+1))
            assert len(ds)==count
            table.update((H,E,e,D) for D in ds)
    return table

start={}
base=list(data('baseline'))
for h,states,groups,count in ((42,468,12,2386),(43,103,3,195)):
    v=[r for r in base if r[0]==h]
    assert len(v)==count
    assert len({(r[1],r[3],r[5]) for r in v})==states
    assert len({(r[1],r[3]) for r in v})==groups
    for r in v:
        if not r[2] and r[6]==1:start[h,*r[3:6]]=r
fees=defaultdict(list)
for a,E,D,c,g,l,s in data('tied'):fees[a,E,D].append((c,g,l,s))
cuts={}
for h,E,e,D,B,u,m,p,mask,xmin,cost in data('cuts'):
    key=h,E,e,D
    a=67-h
    r=start[key]
    assert r[18] & (1<<u) and r[19]<=p+m<=r[20]
    assert e+u+m==D and p+2*B+D==5*a and e==E+2*r[7]
    assert 11*E+max(E+24*r[7],6+6*m+20*r[7])==6*a+cost
    if h==42:
        assert E<=e<=28 and 607*(e+2*B)<=17807+200*B
        if e==28:assert (B,u,m,p,mask)==(0,0,0,97,1)
    if h==43 and e==24:assert (B,u,m,p,mask)==(0,0,0,96,1)
    assert mask>=1 and (mask==1)==(m==0)
    cuts[key,B,u]=mask,xmin,cost
assert {k for k,B,u in cuts}==summaries('groups')
found=set()
for h,E,e,D,B,u,m,p,i,j,k,r,y,z,t,X,lo,hi,hh,bb,W,Q in data('population'):
    key=h,E,e,D
    assert key not in found
    found.add(key)
    a=67-h
    mask,mnx,cost=cuts[key,B,u]
    rec=start[key]
    n=i+j+k
    assert mask & (1<<n) and mnx<=X and D==e+u+m
    assert p+2*B+D==5*a and m+2*hh==5*i+6*j+7*k
    assert m>=5*i+4*j+3*k and (n==0 or m>=3*n+2)
    assert all(s*X>=c+g*m-l*n for c,g,l,s in fees[a,E,D])
    assert max(0,5*i+6*j+7*k-4*n)<=lo<=hi<=3*(h-r-y-z-t)
    assert (hi-lo)%2==0 and 2*bb+p==9*h+X-lo
    assert W==18*a-D-u+2*(2*bb+p)+2*hh+m
    assert Q+6*r+16*y+30*z+44*t==29*W
    assert rec[8]<=W-2*(hi-lo) and rec[9]<=Q-58*(hi-lo)
    assert X==r+2*y+3*z+4*t and rec[10]<=X<=rec[11]
    assert rec[12]<=r+y+z+t<=min(h-n,rec[13]) and rec[14]<=y+z+t and rec[15]<=z+t and t<=rec[16]
    assert 10*r+16*y+16*z+8*t>=cost
    if h==42 and e==28:
        L=h-r-y-z-t
        for tau in range(lo,hi+1,2):
            assert any(11*b6+12*b7+9*b8+5*(L-b6-b7-b8)+3*r>=18
                       for b6 in range(L+1) for b7 in range(L-b6+1)
                       for b8 in range(L-b6-b7+1) if 3*b6+2*b7+b8==tau)
assert found==summaries('survivors')
assert Counter(k[0] for k in found)=={42:1019,43:78}
assert Counter(k[0] for k in {(h,E,D) for h,E,e,D in found})=={42:270,43:56}
print('Independent incidence, cost, range and witness checks passed')
