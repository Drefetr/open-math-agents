"""Second certificate for 112 and 113, dispensing with all exterior hypotheses."""
from collections import Counter
import csv
from pathlib import Path
import sys

from Verify import here

if not __debug__:
    raise RuntimeError("Assertions required")


def ten(b,small):
    """Check the 13+8+5 price also on all tens, with no neighbour cap."""
    data=list(csv.reader((here/'Populations.csv').open()))
    cert,=[r[8] for r in data if r[:7]=='113 18 13 8 5 0 0'.split()]
    w=cert.split()
    p=list(map(int,w[:6]))
    c=dict(tuple(map(int,x.split(':'))) for x in w[6:])
    assert p[5]==0 and 3000 not in c and 13*p[0]+8*p[1]+5*p[2]>0
    offers={8:set(),9:set()}
    for d,labs in small:
        if sum(x>=2000 for x in labs)>5 or sum(1000<=x<2000 for x in labs)+(d==9)>8:
            continue
        value=p[d-8]
        for x in labs:
            j,v=divmod(x,1000)
            if j==2:
                offers[d].add(v//10)
                value+=c.get(1000+v//10 if d==8 else 2000,0)
            elif j!=d-8:
                value+=(17-2*d)*c.get(v,0)
        assert value<=0
    seen=0
    for line in (b/'catalogue').open():
        g=list(map(int,line.split()))
        if len(g)!=10:
            continue
        seen+=1
        l=[10*x.bit_count() for x in g]
        for h in range(1024):
            forced=value=0
            for i,x in enumerate(g):
                y=l[i]+(x&h).bit_count()
                if h>>i&1:
                    forced+=y not in offers[9]
                elif y in offers[8]:
                    value-=c.get(1000+y,0)
                else:
                    break
            else:
                for k in range(max(forced,h.bit_count()-8),min(h.bit_count(),4)+1):
                    assert p[2]+value+(k-h.bit_count())*c.get(2000,0)<=0
    assert seen==882


def floor(b):
    embedded={tuple(map(int,l.split())) for l in (b/'oriented').open()}
    counts=Counter()
    for line in (b/'freeraw').open():
        m,i,f=map(int,line.split())
        counts[m]+=1
        if f.bit_count()<=5:
            assert (m,i,f) in embedded
    assert counts=={112:70734,113:73443}
    for line in (b/'freesmall').open():
        m,d,*row=map(int,line.split())
        if d==8:
            lights=[x for x in row if x<1000]
            assert len(lights)<=3 and all(x//100==x//10%10 for x in lights)
    # Light graph triangle-free. Its complement must have at least 24 edges.
    assert all(113-8*a+3*a//2<24 for a in range(14,27))
    cells=[]
    for m in [112,113]:
        for a in range(26):
            for k in range(27-a):
                n=26-a-k
                total=2*m-8*a-9*n
                if 10*k<=total<=13*k and a<=13:
                    assert k<=5
                    cells.append((m,a,n,k))
    small={112:[],113:[]}
    for m,src in [(112,'small'),(113,'pairsmall')]:
        for line in (b/src).open():
            M,d,*labs=map(int,line.split())
            if m==M:
                small[m].append((d,labs))
    with (here/'Floor.csv').open() as stream:
        reader=csv.reader(stream)
        header=next(reader)
        for cell in cells:
            row=next(reader)
            assert len(row)==len(header) and tuple(map(int,row[:4]))==cell
            m,a,n,k=cell
            total=2*m-8*a-9*n
            if row[4]=='Pair':
                assert cell in [(113,9,16,1),(113,10,14,2)] and total==10*k
                continue
            if row[4]=='Ten':
                assert cell==(113,13,8,5) and total==10*k
                ten(b,small[m])
                continue
            gap,u,v,r=map(int,row[4:8])
            c=dict(zip(map(int,header[8:]),map(int,row[8:])))
            assert r>=0 and a*u+n*v-r*total==gap>0
            for d,labs in small[m]:
                big=sum(y>=2000 for y in labs)
                if big>k or sum(1000<=y<2000 for y in labs)+(d==9)>n:
                    continue
                charge=sum(c[x%1000] for x in labs if x//1000==9-d)
                assert (u if d==8 else v)+(17-2*d)*charge<=r*big
        assert next(reader,None) is None
    print('Standalone floor verified on',len(cells),'cells after the light count bound')


if __name__=='__main__':
    floor(Path(sys.argv[1]))
