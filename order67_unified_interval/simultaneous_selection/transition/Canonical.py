"""Integer replay for a signing minimizing the number of new bare edges."""
import csv
import io
import json
from pathlib import Path
import sys
import BeforeCompletion as C
from BeforeCompletion import S

HERE = Path(__file__).resolve().parent
METRICS = ('old10','old11','twelve','over11','first9','first8')


def costs(b,h,k,r,g,p,n):
    b0=b-p
    return (int(b>=10 and b0>=6),int(b>=11 and b0>=6),int(b>=12),max(0,b-11),
            int(b0>=9),int(b0>=8))


def columns():
    for (b,h,k,r,g),base,x in C.columns():
        for p in range(b+1):
            for n in range(14-b-h):
                h0=h+p+n
                if h0==1 or (not h and p>n and (n<=1 or h0<=4)):
                    continue
                # B denotes forced balanced bipartite stars. F denotes
                # the exceptional 5-cycle with three positive spokes.
                B=not h and 0<h0<=4 and p==n
                F=not h and h0==5 and n==2
                j=n*int(B)
                u=n*int(F)
                capF=n if h or n>=4 else int(n==3)
                if h:
                    capB=n+4*p
                elif h0<=4:
                    capB=2*(h0//2-p)
                elif h0==5:
                    capB={2:0,3:2}.get(n,n)
                else:
                    capB={2:-4,3:0,4:2}.get(n,n)
                row=base+[int(b-p>=6),n-p,capF-u,capB-j]
                yield (b,h,k,r,g,p,n),row


def prices():
    data=json.loads((HERE/'Canonical.json').read_text())
    assert set(data)==set(METRICS)
    profiles=list(columns())
    m=len(profiles[0][1])-4
    for metric,ys in data.items():
        assert ys
        for y in ys:
            assert y[7]==0 and all(type(v) is int for v in y)
            assert min(y[S.FREE:m]+y[m+1:])>=0
            pairs=[(i,v) for i,v in enumerate(y) if v]
            for key,row in profiles:
                q=costs(*key)[METRICS.index(metric)]
                assert len(y)==len(row) and sum(row[i]*v for i,v in pairs)<=S.UNIT*q
        print(metric,len(ys),'prices verified on',len(profiles),'profiles')
    return m,data


def bounds(H,a,E,D,L,m,data):
    for metric in METRICS:
        yield S.ceil(max(67*y[0]+H*y[1]+a*y[2]+E*y[3]+D*y[4]+y[8]+(29*1336-L)*y[9]+33*y[m]
                         for y in data[metric]))


def run():
    assert sys.argv[1:] in ([],['--write'])
    m,data=prices()
    table=C.losses()
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['H','a','E','D',*METRICS])
    for H in range(33,44):
        scores=[]
        for (a,E,D),L in sorted(table.items()):
            if a>67-H:
                continue
            values=tuple(bounds(H,a,E,D,L,m,data))
            out.writerow((H,a,E,D,*values))
            scores.append(values)
        print(H,len(scores),*map(min,zip(*scores)))
    path=HERE/'Canonical.csv'
    if '--write' in sys.argv:
        path.write_text(buf.getvalue())
    assert path.read_text()==buf.getvalue()


if __name__=='__main__':
    run()
