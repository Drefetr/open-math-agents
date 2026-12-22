"""Last projection, using ca92c378 family prices and the 514 original triples."""
import csv
import hashlib
import json
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys
from join import tables, original

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pure_neighbourhoods'))
from Check import AMBIENT, UNIT, dot, prices
from Families import rhs, PRICES
YMIN=(26,25,24,24,24,26,26,26,28,30,32)


def read33(path=None):
    raw=(HERE/'original24.csv').read_text()
    assert hashlib.sha256(raw.encode()).hexdigest()=='d1febfdbdf5fe2dac34676974148d2b7dd250448fd0f24853d01b11ebe2f2f00'
    values={(t,e,d):x for t,e,d,x in
            (map(int,row) for row in list(csv.reader(raw.splitlines()))[1:])}
    assert len(values)==514 and values.keys()<=original.keys()
    assert all(e<=24 and d<=31 for t,e,d in values)
    if path:
        with Path(path).open() as f:
            source={tuple(int(r[k]) for k in ('a','e','D')):int(r['X_min']) for r in csv.DictReader(f)}
        assert values==source
    return values


@cache
def prices_by_count(h,a,E,debt,internal,delta):
    # delta is a lower bound on the sum of (5-b) over inactive lows.
    out=[]
    for n in range(h+1):
        b=rhs(h,n,E,internal,a)
        assert b[9:12]==[E,E,-internal]
        b[9:11]=[debt,debt]
        start=len(b)-3*len(PRICES)
        assert start==155
        for i in range(start,len(b)):
            b[i]+=delta*PRICES[(i-start)%len(PRICES)]
        vals=[dot(b,y)//UNIT for y in prices()[h-33][n]]
        if min(vals)<0:
            continue
        assert len(vals)>=4
        x,d,w,m=vals[:4]
        x=min(x,*vals[4:],2*h+2*n+d,h+2*n+w+d)
        if x>=4*n and w>=n:
            out.append((n,x,min(w-n,d),w,min(w-n,m)))
    return out


def screen(row,roster):
    H,a,E,e,D=(row[k] for k in ('H','a','E','e','D'))
    if H==33 and (a,e,D) not in roster:
        return None
    r=67-H-a
    def low(mask):
        return (mask & -mask).bit_length()-1
    t=low(row['defect_mask'])
    u=low(row['slack_mask'])
    aa=min(AMBIENT[a-24]-e,5*a-e-u-row['K_range'][0])
    debt=D+t
    internal=min(5*(67-H)-debt,aa+2*(5*r-t))
    assert 0<=aa and 0<=internal and debt>=E
    lo,hi=row['X']
    if H==33:
        lo=max(lo,roster[a,e,D])
    pl,ph=row['P']
    pure=row['pure']
    b0,c0,nmax=pure['pop11_min'],pure['pop12_min'],pure['pop13_max']
    xs=[]
    # B=n11+n12+n13, C=n12+n13, N=n13. Relax the histogram by intervals.
    for n,x,d,w,m in prices_by_count(H,a,E,debt,internal,t):
        if n>nmax or w<b0 or x<lo:
            continue
        cmin=max(n,c0,b0-m)
        bmin=max(b0,cmin)
        bmax=min(ph,w,n+d+m)
        cmax=min(n+d,bmax)
        if cmin>cmax or bmin>bmax or bmax+cmax+n<YMIN[H-33]:
            continue
        lower=max(lo,max(pl,bmin)+max(YMIN[H-33],bmin+cmin+n))
        upper=min(hi,x,ph+bmax+cmax+n)
        if lower<=upper:
            xs.append((n,lower,upper))
    return xs


@cache
def predecessor(a,e,D):
    # Fresh predecessor list, preserving the union and thus the support.
    out=[]
    for (a0,e0,d0),x0 in read33_cached().items():
        if a0!=a or e0<e or d0<D:
            continue
        f,s,_,_=tables[0][33,a,e0,d0]
        out.append((d0-e0-((s & -s).bit_length()-1),f.bit_length()-1,x0))
    return out


@cache
def read33_cached():
    return read33()


def possible(row,upper):
    a,e,D=(row[k] for k in ('a','e','D'))
    for m,f,x in predecessor(a,e,D):
        if x<=upper and any(D-e-int(u)<=m and mask & ((2<<f)-1)
                            for u,mask in row['from33_possible'].items()):
            return True
    return False


def run(source,path):
    roster=read33_cached()
    groups=defaultdict(list)
    totals=defaultdict(set)
    live=defaultdict(set)
    originals=defaultdict(set)
    transfer=defaultdict(set)
    records=0
    prereq=culled=0
    example=defaultdict(list)
    maxima=defaultdict(lambda:[0,0])
    with Path(source).open() as f:
        for line in f:
            row=json.loads(line)
            H,a,E,e,D,j=(row[k] for k in ('H','a','E','e','D','j'))
            totals[H].add((a,E,D))
            xs=screen(row,roster)
            if H==34 and E<=40 and D>=53:
                example[a].append(row['X'][0])
                assert xs==[]
            if xs is None:
                prereq+=1
                continue
            if not xs:
                culled+=1
                continue
            n,x,y=zip(*xs)
            lo,hi=min(x),max(y)
            groups[H,a,E].append((e,D,j,lo,hi,sum(1<<k for k in n)))
            live[H].add((a,E,D))
            maxima[H]=[max(maxima[H][0],E),max(maxima[H][1],D)]
            originals[H].add((a,e,D))
            if possible(row,hi):
                transfer[H].add((a,E,D))
            records+=1
    assert prereq+culled+records==175622
    assert {a:(len(v),min(v)) for a,v in example.items()}=={31:(72,81),32:(52,80),33:(223,78)}
    for a in example:
        assert max(x[1] for x in prices_by_count(34,a,14,53,112,0))==77
    print('H=34 E<=40 D>=53, eliminated 347 records by X>=78 and X<=77')
    print('Rejected by fixed 33, then by pure families, then retained',prereq,culled,records)
    print('H before after induced records Xmin Xmax from33 Emax Dmax')
    with Path(path).open('w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow('H a r E X_min X_max n13_mask records'.split())
        for H in range(33,44):
            x,y,num=999,0,0
            for (h,a,E),v in sorted(groups.items()):
                if H!=h:
                    continue
                lo=min(t[3] for t in v)
                hi=max(t[4] for t in v)
                mask=0
                for t in v:
                    mask|=t[5]
                w.writerow([H,a,67-H-a,E,lo,hi,mask,len(v)])
                x,y,num=min(x,lo),max(y,hi),num+len(v)
            print(H,len(totals[H]),len(live[H]),len(originals[H]),num,x,y,len(transfer[H]),*maxima[H])
    print('Total states, induced triples, groups, states from 33',
          sum(map(len,live.values())),sum(map(len,originals.values())),len(groups),
          sum(map(len,transfer.values())))


if __name__=='__main__':
    if len(sys.argv)==4:
        read33(sys.argv[3])
    run(sys.argv[1],sys.argv[2])
