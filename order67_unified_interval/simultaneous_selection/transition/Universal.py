"""Extend the original degree score to all signed boundaries."""
import csv
from collections import defaultdict
from pathlib import Path
import io
import sys
import ZeroBoundary as Z

HERE=Path(__file__).resolve().parent
C=[-20,-80,-28,24,76,128,180,232,342,394,446]


def mixed():
    peaks=[]
    for h in range(5,14):
        values=[]
        for b0 in range(14-h):
            for h0 in range(h,14-b0):
                for p in range(h0-h+1):
                    n=h0-h-p
                    w=2*(b0+p)+h
                    extra=29*w-Z.B.S.PENALTY[w]+48*n-Z.score(Z.upper(b0,h0))
                    for g in range(5,h+1):
                        adjustment=-5*(h-g-5*(g==5))
                        assert extra+int(h==5)+21*max(h-6,0)<=adjustment
                    values.append(extra)
        peaks.append(max(values))
    assert peaks==[24,0,-26,-52,-81,-110,-139,-168,-197]
    print('Mixed limits',*peaks)


def minimum(c):
    return 66-min((-c)//48,(-c)//44)


def run():
    assert sys.argv[1:] in ([],['--write'])
    Z.local()
    mixed()
    losses=Z.B.losses()
    groups=defaultdict(list)
    with (Z.B.ROOT/'Open33.csv').open() as src:
        for row in csv.DictReader(src):
            a,e0,d0=(int(row[k]) for k in ('a','e','D'))
            for E in map(int,row['E_values'].split('|')):
                if E<16:  # No14.md
                    continue
                for D in range(E,d0+1):
                    L=losses[a,E,D]
                    for e in range(E,min(e0,D)+1,2):
                        for m in [0,*range(5,min(D-e,d0-e0)+1)]:
                            t=min(D-e-m,d0-e0-m)
                            if m==0:
                                t=min(t,d0-D,(d0-e0)//2)
                            c=29*1336-L+29*(2*D-e)-34*m-48*t-522*a-622*33-574*(34-a)
                            assert c>=C[a-24]+max(0,24*m-44)
                            groups[a,e0,d0,m].append(c)
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow('a e0 D0 m score required'.split())
    for key,values in sorted(groups.items()):
        c=min(values)
        out.writerow((*key,c,minimum(c)))
    path=HERE/'Universal.csv'
    if '--write' in sys.argv:
        path.write_text(buf.getvalue())
    assert path.read_text()==buf.getvalue()
    first=[min(min(v) for k,v in groups.items() if k[0]==a) for a in range(24,35)]
    assert first==C
    print('All boundaries',len(groups),'profiles')
    print('Original high requirements',*map(minimum,first))


if __name__=='__main__':
    run()
