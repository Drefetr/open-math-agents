"""Intersect both completions inside each common original bare/defect choice."""
from collections import Counter, defaultdict
from functools import cache
import csv
import sys
from Search import TRANS, Path, read, bounds, accepts, Catalogue, baseline
from CrossingHall import cuts
from BridgeJoin import B, credit


def first(mask):
    assert mask
    return (mask & -mask).bit_length()-1


def load(work, reduced):
    masks=defaultdict(dict)
    with (work/'queries').open() as f:
        expected={v[:-1]:v[-1] for v in (tuple(map(int,l.split())) for l in f)}
    assert len(expected)==26977
    with (work/'Joint.points').open() as f:
        for row in csv.reader(f):
            H,a,E,D,e,j,u,t,b,m,lo,mask=map(int,row)
            k=H,a,E,D,e,j
            limit=expected.pop((*k,u,t,b,m,lo))
            if not mask:
                continue
            assert mask.bit_length()<=limit-lo+1
            assert reduced[k].X<=first(mask)+lo<=mask.bit_length()-1+lo<=reduced[k].Xmax
            masks[H,a,E,D,e,D-e-u,m+67-a-H][t,b]=mask<<lo
    assert not expected
    return masks


def project(work, paths, reduced, lines):
    masks=load(work,reduced)
    orig={v.id:v for v in read(TRANS/'Original5.csv') if v.outcome=='open'}

    @cache
    def endpoints(i,H,a,E,D,e,c,n,p,q,floor,ds):
        # For each (z0,t0) union the possible X from all allowed (b,t).
        # ds=-1 means reversal, with no minimum-positive credit charge.
        o=B.original[i]
        gain=o.D-D
        assert gain>=2*p+q
        mask=defaultdict(int)
        for (t,b),valid in masks[H,a,E,D,e,c,n].items():
            for t0 in B.bits(o.defect_mask):
                if t>t0:
                    continue
                x=floor
                if ds>=0:
                    x=max(x,credit(a,c,n,H,1<<t0,1<<t,ds,e,E))
                points=valid & (-1<<x)
                if points:
                    for z in range(max(0,b-(gain-q)//2),b-p+1):
                        mask[z,t0]|=points
        return mask

    @cache
    def source(i,c0):
        o=B.original[i]
        u0=o.D-o.e-c0
        assert (o.slack_mask>>u0)&1
        return {z for z in B.aa(o.a,o.e,u0,o.K_min,o.K_max)
                if accepts(lines,o.a,o.e,u0,z,c0)}

    results=[]
    rejected=[]
    reasons=Counter()
    for p in paths:
        i,H,a,E,D,e,c,c0,n,s,q,ds,h,d,left,right,x,y=p
        o=B.original[i]
        assert (o.a,o.e,o.D)==(orig[i].a,orig[i].e0,orig[i].D0)
        if a==32 and c0<4:
            reasons['Pages']+=1
            rejected.append((*p,'Pages'))
            continue
        assert c0 in map(int,str(orig[i].m0).split('|'))
        s2=(o.e-e)//2-s
        q2=c0-c-q
        assert min(s,q,s2,q2)>=0 and ds==o.D-2*s-q
        A=endpoints(i,H,a,E,D,e,c,n,s,q,x,ds)
        R=endpoints(i,h,a,E,d,e,c,n,s2,q2,y,-1)
        zset=source(i,c0)
        zmask=tmask=plus=minus=0
        small,large=1000,0
        for z,t0 in A.keys() & R.keys():
            if z not in zset or not left<=z<=right:
                continue
            zmask|=1<<z
            tmask|=1<<t0
            L,M=A[z,t0],R[z,t0]
            plus|=L
            minus|=M
            small=min(small,first(L)+first(M))
            large=max(large,L.bit_length()+M.bit_length()-2)
        if not zmask:
            reasons['common']+=1
            rejected.append((*p,'common'))
            continue
        assert first(plus)>=x and first(minus)>=y
        results.append((*p,zmask,tmask,first(plus),plus.bit_length()-1,
                        first(minus),minus.bit_length()-1,small,large))
    print('Signed removals',dict(reasons),'left',len(results),
          'promotion queries',credit.cache_info(),flush=True)
    header=' '.join(paths[0]._fields)
    Catalogue.save(work,'Signs.csv',header+' z0mask t0mask Xlo Xhi reverseLo reverseHi sumLo sumHi',results)
    Catalogue.save(work,'Removed.csv',header+' reason',rejected)


if __name__=='__main__':
    work=Path(sys.argv[1]).resolve()
    paths=baseline()[2]
    reduced={v[:6]:v for v in read(work/'Joint.csv')}
    project(work,paths,reduced,list(bounds())+cuts())
