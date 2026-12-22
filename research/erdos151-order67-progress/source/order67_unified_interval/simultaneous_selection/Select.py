"""Integer replay of the reduced noncolourable branch. No solver needed."""
import argparse
import csv
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("enable assertions")
HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[1]/'order67_lower33'/'Order67Lower32'/'Order67Excess16'/'Order67Lower30'/'prior'
sys.path.insert(0, str(PRIOR))
from Order67G11Verify import contacts

UNIT = 10**7
THETA = [0]*10+[6,16,30,44]
FREE = 8
PENALTY = [(THETA[i//2]+THETA[(i+1)//2])//2 for i in range(27)]


def dimension(outer,ordinary,equal):
    """Dimension of the space with opposite signs on ordinary edges."""
    adj={i:[] for i in outer}
    for pairs,sign in [(ordinary,-1),(equal,1)]:
        for u,v in pairs:
            adj[u].append((v,sign))
            adj[v].append((u,sign))
    seen={}
    dim=0
    for v in outer:
        if v in seen:
            continue
        seen[v]=1
        free=True
        stack=[v]
        while stack:
            x=stack.pop()
            for y,s in adj[x]:
                if y not in seen:
                    seen[y]=s*seen[x]
                    stack.append(y)
                elif s*seen[x]!=seen[y]:
                    free=False
        dim+=free
    return dim


def block(g,edges,mask):
    """Agent 2's projected triangle rows in a link with marked outside positions."""
    D={i for i in range(g) if mask>>i&1}
    I=set(range(g))-D
    outside=[(u,v) for u,v in edges if u in D and v in D]
    inside=[(u,v) for u,v in edges if u in I and v in I]
    a=dimension(D,outside,[])
    phi=2*len(inside)+3*(len(edges)-len(inside)-len(outside))-3*len(I)-6*a
    def change(skip):
        pairs=[]
        for y in I:
            if skip and any(y in e for e in inside):
                continue
            X=[u+v-y for u,v in edges if y in (u,v) and u+v-y in D]
            pairs.extend((X[0],v) for v in X[1:])
        return 6*(a-dimension(D,outside,pairs))-3*len(pairs)
    return 32*phi+44*change(False)//3+4*change(True)


@lru_cache(None)
def crossing(g):
    # Exact crossing adjustments on the two smallest unpeeled links.
    assert g in (6,7)
    best = [-1000]*(g+1)
    def extend(n,edges):
        if n<g:
            for mask in range(1<<n):
                if all(not (mask>>i & mask>>j & 1) for i,j in edges):
                    extend(n+1,edges+[(i,n) for i in range(n) if mask>>i & 1])
            return
        for mask in range(1<<g):
            j=mask.bit_count()
            if all(any(y in e for e in edges) for y in range(g)):
                best[j]=max(best[j],block(g,edges,mask))
    for s in range(5,g+1,2):
        extend(s,[(i,(i+1)%s) for i in range(s)])
    return best


@lru_cache(None)
def upper(g):
    # Bound the same projected row score for arbitrary larger links.
    T=(g-1)**2//4+1
    values=[]
    for j in range(g+1):
        u=g-j
        best=-10**6
        for p2 in range(min(T,j*j//4)+1):
            # External signless rank at most p2. Bipartite for j<=4.
            low=max(j-p2,int(1<=j<=4))
            for p1 in range(min(T-p2,u*j,j*(g-3)-2*p2)+1):
                p0=min(T-p1-p2,u*u//4,(u*(g-3)-p1)//2)
                if p0<0 or 2*p0+p1<u or 2*p2+p1<j:
                    continue
                z=max(0,p1-u)
                # Both pieces together decrease with lambda, so use low.
                val=32*(2*p0+3*p1-3*u-6*low)
                val+=44*min(low,2*low-z)+12*low
                best=max(best,val)
        values.append(best)
    return values


@lru_cache(None)
def rank(g,k):
    result=[]
    for m in range(7,14):
        for price in (32,35,40,48,64,80,96,128,160,224,320):
            if g in (0,5):
                value=0
            elif k or g>m:
                value=price*(g-k)
            else:
                caps=crossing(g) if g<=7 else upper(g)
                value=max(v-price*j for j,v in enumerate(caps))
            result.append(value)
    return result


def columns():
    for b in range(14):
        for h in (0,*range(5,14-b)):
            d,w=b+h,2*b+h
            if d<6:
                continue
            L={10:122,11:146,12:164}.get(b,contacts(13,67,d,b))
            X=max(b-9,0)
            for k in (0,*range(8,h+1)):
                f=int(k>0)
                e=max(k-8,0)
                for r in range(b+1):
                    if 8*r+24*(b-r)+18*h<L:
                        continue
                    V=f*((w-4)*k+18*(h-k)-L)+2*r*(b-1)
                    C=2*b*(d-1)+h*(h-4)-L
                    loss=private=0
                    if X:
                        F=2*(66-d)-L//2
                        loss=2*max(0,8*r-F)
                        z={10:100,11:8,12:3,13:0}[b]
                        private=max(loss,2*(8*r-(14-b)*(b-r)-2*z))
                    refund=2*f*(b-r)*r
                    assert V-private+refund+16*(b*f-r) <= 6*f-11*e+18*int(b>=6)
                    for g in ([0] if h==0 else range(max(5,k),h+1)):
                        row=[1,int(b>=6),f,e,f*(5-b),r-b*f,h-g-5*(g==5),0,
                             13-d,29*w-PENALTY[w],V-loss,V-private+refund,
                             C-loss,C-private+refund,*rank(g,k)]
                        for u in (1,2,3,4):
                            beta=2*(b-r)*max(0,u-4*e)*f
                            pay=0 if not X else max(0,(32+u)*r-4*min(F,(14-b)*(b-r)+2*z))
                            row.append(4*(V+refund)-2*pay+beta)
                        yield (b,h,k,r,g),row,X


def table(exe,m):
    data=subprocess.check_output([str(exe),str(m)])
    rows=[tuple(map(int,line.split(b','))) for line in data.splitlines()[1:]]
    assert [(a,e,d) for a,e,d,L,weak in rows]==[
        (a,e,d) for a in range(m,35) for e in range(12,83,2) if 2*e>a
        for d in range(e,5*a+1)]
    assert all(L<=weak for a,e,d,L,weak in rows)
    return rows


def verify_prices():
    data=json.loads((HERE/'Prices.json').read_text())
    assert set(data)=={'X','pure','eleven'}
    assert all(2*PENALTY[w]==min(THETA[i]+THETA[w-i] for i in range(14)
               if 0<=w-i<=13) for w in range(27))
    assert all(0<=b-a<=7 for a,b in zip(PENALTY,PENALTY[1:]))
    assert max(PENALTY[:19])==0
    rows=list(columns())
    for metric,prices in data.items():
        assert prices
        for y in prices:
            assert y[7]==0 and all(type(v) is int for v in y) and min(y[FREE:])>=0
            pairs=[(i,v) for i,v in enumerate(y) if v]
            for (b,h,k,r,g),row,x in rows:
                q={'X':x,'pure':int(x>0),'eleven':int(b>=11)}[metric]
                assert len(y)==len(row)
                assert sum(row[i]*v for i,v in pairs)<=UNIT*q
        print(metric,len(prices),'prices verified on',len(rows),'profiles',flush=True)
    return data


def ceil(z):
    return -((-z)//UNIT)


def replay(m,rows,prices,summary,groups,full):
    import itertools
    for H in range(33,44):
        I=67-H
        if I<m:
            continue
        minima=[10**9]*3
        refined=[10**9]*3
        n=removed=saved=0
        by_t=itertools.groupby(rows,key=lambda x:x[:2])
        for (a,e),block in by_t:
            if a>I:
                continue
            # Compact the prices with identical slopes in debt and loss.
            functions=[]
            for metric in ('X','pure','eleven'):
                lines={}
                for y in prices[metric]:
                    c=67*y[0]+H*y[1]+a*y[2]+e*y[3]+y[8]+29*1336*y[9]
                    key=(y[4],y[9])
                    lines[key]=max(c,lines.get(key,c))
                functions.append([(c,u,v) for (u,v),c in lines.items()])
            def score(f,d,L):
                return max(c+u*d-v*L for c,u,v in f)
            vals=[]
            for _,_,D,L,W in block:
                n+=1
                x,p,b=[ceil(score(f,D,L)) for f in functions]
                old=ceil(score(functions[0],D,W))
                assert x>=old
                saved+=int(x>old)
                status='open'
                if x>4*H or p>H or b>H:
                    status='forced' if x>4*H>=old else 'price'
                    removed+=1
                else:
                    vals.append((D,x,p,b))
                    for j,v in enumerate((x,p,b)):
                        minima[j]=min(minima[j],v)
                        if m!=24 or a!=24 or e>=20:
                            refined[j]=min(refined[j],v)
                if full:
                    full.writerow((m,H,I-a,a,e,D,L,W,old,x,p,b,status))
            if vals:
                groups.writerow([m,H,I-a,a,e,len(vals),vals[0][0],vals[-1][0],
                                *[min(t[j] for t in vals) for j in (1,2,3)]])
            else:
                groups.writerow([m,H,I-a,a,e,0,*['']*5])
        summary.writerow([m,H,n,removed,saved,*minima,*refined])
        print(m,H,*minima,'24-edge floor',*refined,'removed',removed,'gain',saved,flush=True)


def run():
    import io
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='refresh the two CSV tables')
    parser.add_argument('--all',type=Path,help='write every debt row to this file')
    args=parser.parse_args()
    prices=verify_prices()
    out=[io.StringIO(),io.StringIO()]
    summary,groups=(csv.writer(x,lineterminator='\n') for x in out)
    summary.writerow('m H rows excluded improves_X X pure eleven X24 pure24 eleven24'.split())
    groups.writerow('m H inactive a E open D_min D_max X pure eleven'.split())
    file=args.all.open('w',newline='') if args.all else None
    full=csv.writer(file) if file else None
    if full:
        full.writerow('m H inactive a E D loss unfocused X_unfocused X pure eleven status'.split())
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'tree'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'Tree.cpp'),'-o',str(exe)],check=True)
        for m in (24,22,25):
            replay(m,table(exe,m),prices,summary,groups,full)
    if file:
        file.close()
    for name,buf in zip(('Bounds.csv','Reduced.csv'),out):
        path=HERE/name
        if args.write:
            path.write_text(buf.getvalue())
        assert path.read_text()==buf.getvalue()
    print('All signed bounds and conditional profiles reproduced.')


if __name__=='__main__':
    run()
