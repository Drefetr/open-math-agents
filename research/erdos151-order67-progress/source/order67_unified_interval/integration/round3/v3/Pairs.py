"""Retain the same original bare count and support deficit on both sides."""
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from Search import read, Catalogue, BASE
from Signs import first, B, credit


def decode(v):
    return int(v,0) if isinstance(v,str) else v


@cache
def project(left,right,lo,hi):
    L=R=total=0
    for x in B.bits(left):
        if x>hi:break
        ys=right & ((2<<(hi-x))-(1<<max(0,lo-x)))
        if ys:
            L|=1<<x
            R|=ys
            total|=ys<<x
    return L,R,total


def main(work):
    v1=HERE.parent/'v1'
    pts=defaultdict(dict)
    for H,a,E,D,e,j,u,t,b,m,lo,X in read(v1/'Points.csv.gz'):
        if X:pts[H,a,E,D,e,D-e-u,m+67-H-a][t,b]=X<<lo
    supports=defaultdict(set)
    for s in read(HERE/'SupportInput.csv.gz'):
        supports[s.supportID].add((s.t0,decode(s.plusDefects),decode(s.minusDefects),s.XsumFloor))
    ids={v.id for v in read(v1/'Origins.csv')}
    path={i:p for i,p in enumerate(read(BASE/'Transport.csv.gz'),1) if p.id in ids and (p.a!=32 or p.c0>=4)}
    original=dict(zip(path,read(v1/'Signs.csv.gz'),strict=True))
    assert len(path)==135629 and all(original[i][:18]==p for i,p in path.items())

    @cache
    def side(H,a,E,D,e,c,n,sd,p,x,t0,tm,plus):
        data=defaultdict(int)
        for (t,b),values in pts[H,a,E,D,e,c,n].items():
            if t>t0 or not (tm>>t&1):continue
            if plus:values &= -1<<credit(a,c,n,H,1<<t0,1<<t,sd,e,E)
            if not values&x:continue
            for z in range(max(0,b-p-(sd-D)//2),b-p+1):
                data[z]|=values&x
        return dict(data)

    out=[]
    red={v[:6] for v in read(work/'Joint3.csv')}
    lost=[]
    changes=[0]*6
    for v in read(HERE/'RouteInput.csv.gz'):
        p=original[v.transport]
        assert (p.id,p.H,p.a,p.E,p.D,p.e,p.c,p.c0,p.support,p.plusAA,p.plusAO,p.signedD,p.reverseH,p.reverseD)==(
            v.id,v.H,v.a,v.E,v.D,v.e,v.c,v.c0,v.n,v.plusAA,v.plusAO,v.signedD,v.reverseH,v.reverseD)
        assert (v.H,v.a,v.E,v.D,v.e,1) in red and (v.reverseH,v.a,v.E,v.reverseD,v.e,1) in red
        assert v.reverseSignedD==v.D0-2*((v.e0-v.e)//2-v.plusAA)-(v.c0-v.c-v.plusAO)
        zset=decode(v.z0mask)
        assert not zset & ~p.z0mask
        X,Y=decode(v.Xmask),decode(v.reverseXmask)
        L=R=S=Z=T=0
        for t0,t1,t2,k in supports[v.supportID]:
            assert p.t0mask>>t0&1
            left=side(v.H,v.a,v.E,v.D,v.e,v.c,v.n,v.signedD,v.plusAA,X,t0,t1,True)
            right=side(v.reverseH,v.a,v.E,v.reverseD,v.e,v.c,v.n,v.reverseSignedD,
                       (v.e0-v.e)//2-v.plusAA,Y,t0,t2,False)
            for z in left.keys() & right.keys():
                if not (zset>>z&1):continue
                l,r,s=project(left[z],right[z],max(k,v.sumLo),v.sumHi)
                if not s:continue
                L|=l
                R|=r
                S|=s
                T|=1<<t0
                Z|=1<<z
        if not S:
            lost.append((v.transport,v.id))
            continue
        old=v.Xlo,X.bit_length()-1,v.reverseXlo,Y.bit_length()-1,v.sumLo,v.sumHi
        new=first(L),L.bit_length()-1,first(R),R.bit_length()-1,first(S),S.bit_length()-1
        for i,(o,r) in enumerate(zip(old,new)):
            assert r<=o if i%2 else r>=o
            changes[i]+=int(o!=r)
        out.append((v.transport,v.id,v.H,v.a,v.E,v.D,v.e,v.c,v.n,v.reverseH,v.reverseD,
                    *new,hex(Z),hex(T),hex(L),hex(R),hex(S)))
    assert len(out)==53860 and not lost
    assert len({r[1] for r in out if not r[7]})==92
    assert sum(not r[7] for r in out)==42741
    assert not any(changes)
    print('Signed rows',len(out),'lost',len(lost),'endpoint changes',changes,flush=True)
    print('Parent IDs',len({r[1] for r in out}),'zero cut',sum(r[7]==0 for r in out),
          'IDs with zero',len({r[1] for r in out if not r[7]}))
    print('Completed states',len({r[2:6] for r in out}),len({(r[9],r[3],r[4],r[10]) for r in out}))
    save=Catalogue.save
    save(work,'Paired3.csv','transport id H a E D e c n reverseH reverseD Xlo Xhi reverseLo reverseHi sumLo sumHi z0mask t0mask Xmask reverseXmask sumMask',out)
    stats=[]
    for s in range(5):
        group=[v for v in out if 134-2*v[3]-v[2]-v[9]==s]
        stats.append((s,len(group),min(v[15]-2*v[4] for v in group),max(v[16]-2*v[4] for v in group)))
    print('Paired surplus by total inactive',stats,flush=True)
    save(work,'Signed3.csv','s pairs min_sum_minus_2E max_sum_minus_2E',stats)


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve()/'transfer')
