"""Intersect both signed completions with fixed support and crossing count."""
import csv
import gzip
import sys
from collections import defaultdict
from pathlib import Path
from functools import cache
from Pair33 import BASE, NEW, save, rows

sys.path.insert(0,str(NEW))
import Bridge as B


def records(path):
    with gzip.open(path,'rt') as f:
        data=csv.reader(f)
        next(data)
        yield from (tuple(map(int,line)) for line in data)


def index():
    live={int(x['id']) for x in rows(NEW/'Original3.csv') if x['outcome']=='open'}
    assert len(live)==141
    pre={tuple(x[:6]):x for x in B.pre}
    assert len(pre)==12172
    groups=defaultdict(list)
    for row in records(BASE/'Pairs33.csv.gz'):
        idx,H,a,E,D,e,j,x,u,t,m,c,c0,n,_,_,_=row
        if idx not in live:continue
        origin=B.original[idx]
        assert E<=e<=origin.e<=22 and c<=c0<=origin.D-origin.e<=9 and n<=2
        v=pre[row[1:7]]
        if H==33 and (a!=34 or E!=18 or e!=18 or c or D>23):continue
        mask=dict(tuple(map(int,q.split('/'))) for q in v.pairs.split('|')).get(u,0)
        mask&=(1<<origin.defect_mask.bit_length())-1
        if not mask:continue
        z=B.aa(a,e,u,v.Klo,v.Khi)
        if not z:continue
        hi=min(v.Xhi,B.residual[v[:6]][1])
        lo=max(v.Xlo,x,origin.X_min,B.stab[H,a,E],69+D if H==33 else 0)
        r=67-a-H
        maxW=18*a-2*D+e+2*c+2*(n==2)+18*H+2*hi+10*r
        if maxW<v.Wmin or lo>hi:continue
        groups[idx,E,e,c,c0,n].append((v,mask,z[0],z[-1],lo,hi))
    return groups


@cache
def credit(a,c,n,H,oldmask,finalmask,ds,e,E):
    # Restrict the canonical promotion table to this same exterior support.
    from Promote import PATTERNS,pool
    best=None
    for hs in PATTERNS[c]:
        if len(hs)!=n:continue
        for k,v in pool(hs).items():
            if k[0]>34-a or 67-a-k[1]!=H or not finalmask>>k[3]&1:continue
            for l,w in pool((0,)*(34-a-k[0])).items():
                if not oldmask>>(k[2]+l[2])&1:continue
                value=min(v[0]+w[0],v[-1]+w[-1]+4*(ds-e-c))
                best=value if best is None else max(best,value)
    if best is None:return 1000
    return (29*1336-B.L[a,E,ds]-522*a+29*(2*ds-e-c)-534*33-best+43)//44


def expansion():
    for (idx,E,e,c,c0,n),group in sorted(index().items()):
        o=B.original[idx]
        a,d0=o.a,o.D
        i=(o.e-e)//2
        delta=c0-c
        u0=d0-o.e-c0
        z0=B.aa(a,o.e,u0,o.K_min,o.K_max)
        if not z0:continue
        for p in range(i+1):
            for q in range(delta+1):
                if i and p+q in (0,i+delta):continue
                ds=d0-2*p-q
                def side(s,t):
                    for v,mask,lo,hi,x,X in group:
                        gain=d0-v.D
                        if gain<2*s+t:continue
                        if 2*(2*s+t)>=2*i+delta and (idx,v[:6]) not in B.better:continue
                        left=max(z0[0],lo-(gain-t)//2)
                        right=min(z0[-1],hi-s)
                        if left<=right:
                            yield v,mask,x,X,left,right
                other=list(side(i-p,delta-q))
                if not other:continue
                for v,mask,x,X,left,right in side(p,q):
                    for w,rev,y,Y,l,r in other:
                        if max(l,left)>min(r,right):continue
                        # A single original inactive defect total must cover
                        # the reversed side as well as the canonical DP.
                        old=o.defect_mask & ~((1<<min(B.bits(rev)))-1)
                        if not old:continue
                        floor=max(x,credit(a,c,n,v.H,old,mask,ds,e,E))
                        if floor>X:continue
                        yield (idx,v.H,a,E,v.D,e,c,c0,n,p,q,ds,w.H,w.D,
                               max(l,left),min(r,right),floor,y)


def project(write):
    permitted=set()
    for x in rows(NEW/'Routes3.csv'):
        k=tuple(int(x[t]) for t in 'HaEDem')
        for idx in B.bits(int(x['parent_bits'],16)):
            permitted.add((idx,*k))
    pairs=sorted(set(expansion()))
    assert all(v[:7] in permitted for v in pairs)
    assert len(pairs)==175823 and len({v[:7] for v in pairs})==2886
    assert {v[0] for v in pairs if v[8]==2}=={229,278,328,378}
    assert len({v[0] for v in pairs if v[8]==0})==141
    assert all(v[16]>=79+2*(67-v[1]-v[2])+v[8] for v in pairs)
    save('Transport.csv.gz',
         'id H a E D e c c0 support plusAA plusAO signedD reverseH reverseD z0lo z0hi minX reverseMinX',
         pairs,write)
    print('joint transports',len(pairs),'parent links before',len(permitted),'after',len({v[:7] for v in pairs}))
    result=[]
    for label,choose in [('minimum',lambda v:(v[1],v[4],v[16])),
                         ('reverse',lambda v:(v[12],v[13],v[17]))]:
        proj=set()
        for v in pairs:
            idx,_,a,E,_,e,c,c0,n=v[:9]
            H,D,x=choose(v)
            proj.add((H,a,E,D,e,c,n,idx,x))
        def line(k,g):
            return (label,k,len({v[7] for v in g}),len({v[:4] for v in g}),
                    len({v[:3] for v in g}),len({v[:5] for v in g}),
                    len({v[:6] for v in g}),min((v[-1] for v in g),default=''))
        result.append(line('all',proj))
        print(*result[-1])
        for axis,vals,fun in [('H',range(33,43),lambda v:v[0]),('r',range(3),lambda v:67-v[0]-v[1]),
                              ('n',range(3),lambda v:v[6]),('E',range(16,23,2),lambda v:v[2])]:
            for val in vals:result.append(line(axis+str(val),[v for v in proj if fun(v)==val]))
    save('Transport.csv','sign stratum origins states groups records cuts minX',result,write)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    project('--write' in sys.argv)
