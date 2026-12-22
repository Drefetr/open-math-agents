"""Replay the paired fibres and write or verify all projections. Run with -B."""
import csv
import gzip
import io
import sys
from bisect import bisect_left
from collections import Counter,defaultdict
from functools import cache
from pathlib import Path
from Common import active, highs, mixed, xrequirements, J
from Completed import completed
from ZeroBoard import fails

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
V3=ROOT/'integration/round3/v3'
V4=ROOT/'integration/round4'
sys.path.insert(0,str(V3.parent))
from Search import read
from Signs import credit
bits=J.bits

if not __debug__:
    raise RuntimeError('Enable assertions')


def decode(v):
    return int(v,0) if isinstance(v,str) else v


def save(name,header,rows):
    stream=io.StringIO()
    w=csv.writer(stream,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    data=stream.getvalue().encode('ascii')
    path=HERE/name
    if '--write' in sys.argv:
        if name.endswith('.gz'):
            with path.open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as z:
                z.write(data)
        else:
            path.write_bytes(data)
    check=path.read_bytes()
    if name.endswith('.gz'):
        check=gzip.decompress(check)
    assert data==check,name


points=defaultdict(dict)
supports=defaultdict(list)


def load():
    for H,a,E,D,e,j,u,t,z,m,off,mask in read(V3.parent/'v1/Points.csv.gz'):
        r=67-H-a
        if mask and 26<=a<=31 and e<=20 and 35<=H<=41 and m+r<=2:
            assert j==1
            c=D-e-u
            if c not in (0,5,6,7,8,9):continue
            key=H,a,E,D,e,c,m+r
            assert (t,z) not in points[key]
            points[key][t,z]=mask<<off
    for s in read(V3/'SupportInput.csv.gz'):
        supports[s.supportID].append((s.oldMask,s.plusMask,s.minusMask,s.t0,
                                       decode(s.plusDefects),decode(s.minusDefects),s.XsumFloor))


@cache
def side(H,a,E,D,e,c,n,sd,p):
    res=defaultdict(dict)
    assert sd>=D
    for (t,z),mask in points[H,a,E,D,e,c,n].items():
        mask &= completed(a,e,c,D,z,n,67-a-H,t)
        if not mask:continue
        group=res[t]
        for b in range(max(0,z-p-(sd-D)//2),z-p+1):
            group[b]=group.get(b,0)|mask
    return dict(res)


@cache
def groups(sid,a,e,c,n,req,E,H,sd):
    rows=defaultdict(int)
    for old,left,right,t,L,M,k in supports[sid]:
        table=mixed(a,e,c,n,req,old,left,right)
        for (l,r),amount in table.get(t,{}).items():
            if max(l,r)>t or not L>>l&1 or not M>>r&1:continue
            lo=credit(a,c,n,H,1<<t,1<<l,sd,e,E)
            rows[l,r,lo,33-n+old.bit_count(),k,amount]|=1<<t
    return tuple((*key,v) for key,v in rows.items())


@cache
def matrix(a,e,c,k):
    return highs(a,e,c)[k].tolist()


@cache
def unrestricted(L,R,S):
    return tuple((x,R&(S>>x)) for x in bits(L) if R&(S>>x))


@cache
def projections(rel):
    L=R=S=N=0
    for x,y in rel:
        assert y
        L|=1<<x
        R|=y
        S|=y<<x
        N+=y.bit_count()
    return L,R,S,N


def joint(v,L,R,S,Z,T):
    a,e,c,n=v.a,v.e,v.c,v.n
    i=(v.e0-e)//2
    p,q=v.plusAA,v.plusAO
    d=v.c0-c
    u=v.D0-v.e0-v.c0
    assert u>=0 and v.signedD==v.D0-2*p-q and v.reverseSignedD==v.D0-2*(i-p)-d+q
    req=xrequirements(i,p,c,d,q) if n==1 else (0,0,0)
    A=side(v.H,a,v.E,v.D,e,c,n,v.signedD,p)
    B=side(v.reverseH,a,v.E,v.reverseD,e,c,n,v.reverseSignedD,i-p)
    if not A or not B:return (),0,0,'Completed'
    act={z:active(a,e,c,n,u,p,i-p,q,d-q,z) for z in bits(Z)}
    keep={}
    zmask=tmask=0
    for l,r,lo,count,k,amount,ts in groups(v.supportID,a,e,c,n,req,v.E,v.H,v.signedD):
        if not ts&T or l not in A or r not in B:continue
        LL=L&(-1<<lo)
        sums=S&(-1<<k)
        if not sums or not LL:continue
        mat=matrix(a,e,c,count)
        mx=4*count
        for z,left in A[l].items():
            if z not in act:continue
            X=left&LL
            Y=B[r].get(z,0)&R
            if not X or not Y:continue
            # Check a common top pair, falling back to exact row testing
            # if its sum is absent. This shortcut is only for existence.
            x,y=X.bit_length()-1,Y.bit_length()-1
            bound=-act[z]-amount
            if mat[min(x,mx)][min(y,mx)]<bound:continue
            if not sums>>(x+y)&1 and not any(
                mat[min(j,mx)][min(ys.bit_length()-1,mx)]>=bound
                for j,ys in unrestricted(X,Y,sums)):continue
            tmask|=ts&T
            zmask|=1<<z
            key=(count,X,Y,sums)
            if key not in keep or bound<keep[key]:keep[key]=bound
    result=defaultdict(int)
    # Inclusion pruning is on complete rectangles with their sum masks
    # and common-score thresholds. It never combines two assignments.
    chosen=defaultdict(list)
    for (count,X,Y,sums),bound in sorted(keep.items(),key=lambda pair:pair[1]):
        if any(not (X&~b or Y&~d or sums&~s) for b,d,s in chosen[count]):
            continue
        chosen[count].append((X,Y,sums))
        mat=matrix(a,e,c,count)
        mx=4*count
        for x,ys in unrestricted(X,Y,sums):
            need=bisect_left(mat[min(x,mx)],bound)
            if need<=mx and ys>>need:
                result[x]|=ys&(-1<<need)
    rel=tuple(sorted(result.items()))
    assert bool(rel)==bool(zmask)==bool(tmask)
    return rel,zmask,tmask,'Common' if not rel else 'retained'


def data():
    red={tuple(k):(lo,hi,near) for *k,lo,hi,near in read(V4/'Reduced.csv.gz')}
    origins={v.id:v for v in read(V3.parent/'v1/Origins.csv')}
    for v,p in zip(read(V3/'RouteInput.csv.gz'),read(V3/'Paired3.csv.gz'),strict=True):
        assert p[:11]==(v.transport,v.id,*v[4:13])
        a,e,c,n=v.a,v.e,v.c,v.n
        o=origins[v.id]
        assert (a,v.e0,v.D0)==(o.a,o.e0,o.D0)
        L,R,S,Z,T=map(decode,(p.Xmask,p.reverseXmask,p.sumMask,p.z0mask,p.t0mask))
        for H,D,mask in ((v.H,v.D,L),(v.reverseH,v.reverseD,R)):
            lo,hi,near=red[H,a,v.E,D,e,1]
            assert lo<=next(bits(mask))<=mask.bit_length()-1<=hi
            assert not ((mask>>67)&16383)&~near
        assert projections(unrestricted(L,R,S))[:3]==(L,R,S)
        yield v,(L,R,S,Z,T)


def main():
    load()
    relations={():0}
    rows=[]
    totals=Counter()
    for i,(v,params) in enumerate(data()):
        L,R,S,Z,T=params
        N=projections(unrestricted(L,R,S))[3]
        rel,z,t,why=joint(v,*params)
        k=relations.setdefault(rel,len(relations))
        x,y,s,n=projections(rel)
        assert not (x&~L or y&~R or s&~S or z&~Z or t&~T)
        board=not v.c and fails((v.e0-v.e)//2,v.c0,v.plusAA,v.plusAO)
        reason='Order31' if v.a==31 else 'ZeroBoard' if board else why
        live=reason=='retained'
        totals[why]+=1
        totals[reason,'first']+=1
        totals['initial']+=N
        totals['joint']+=n
        totals['final']+=n*live
        rows.append((v.transport,v.id,v.e0,v.D0,v.H,v.a,v.E,v.D,v.e,1,v.reverseH,v.reverseD,
                     v.c,v.n,v.c0,v.plusAA,v.plusAO,v.signedD,v.reverseSignedD,v.supportID,
                     *map(hex,params),N,k,n,why,int(board),reason,k*live,
                     *(hex(m*live) for m in (x,y,s,z,t)),n*live))
        if i%10000==0:print(i,len(relations),totals,flush=True)
    print('end',len(relations),totals,flush=True)
    assert len(rows)==53860
    header=('transport id e0 D0 H a E D e j reverseH reverseD c n c0 plusAA plusAO signedD reverseSignedD supportID '
            'inputXmask inputReverseXmask inputSumMask inputZ0mask inputT0mask inputPairs '
            'jointRelation jointPairs jointReason boardExcluded reason relationID '
            'Xmask reverseXmask sumMask z0mask t0mask pairs')
    save('Compatibility.csv.gz',header,rows)
    save('Relations.csv.gz','relationID X reverseXmask',
         ((idx,x,hex(y)) for rel,idx in relations.items() for x,y in rel))


if __name__=='__main__':
    main()
