"""Exact signed-host replay prior to diameter completion. See BeforeCompletion.md."""
import csv
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import Select as S


def columns():
    # Retain the ordinary columns. Rebuild *all* large pure columns with
    # the basic floor and restore the columns previously excluded by d<6.
    yield from (entry for entry in S.columns() if entry[0][0] < 10)
    for b,h in [(b,0) for b in (*range(6),10,11,12,13)]+[(0,5)]:
        d,w=b+h,2*b+h
        L=S.contacts(13,67,d,b)
        for r in range(b+1):
            if 8*r+24*(b-r)+18*h<L:
                continue
            V=2*r*(b-1)
            C=2*b*(d-1)+h*(h-4)-L
            F=2*(66-d)-L//2
            z={10:100,11:8,12:3,13:0}.get(b,0)
            F2=min(F,(14-b)*(b-r)+2*z)
            loss=2*max(0,8*r-F) if b>=10 else 0
            private=2*max(0,8*r-F2) if b>=10 else 0
            row=[1,int(b>=6),0,0,0,r,-5*int(h==5),0,13-d,29*w-S.PENALTY[w],
                 V-loss,V-private,C-loss,C-private,*S.rank(h,0)]
            for u in (1,2,3,4):
                pay=max(0,(32+u)*r-4*F2) if b>=10 else 0
                row.append(4*V-2*pay)
            yield (b,h,0,r,h),row,max(b-9,0)


def prices():
    data=json.loads((HERE/'BeforeCompletion.json').read_text())
    assert set(data)=={'X','pure','eleven'}
    profiles=list(columns())
    for metric,ys in data.items():
        assert ys
        for y in ys:
            assert y[7]==0 and all(type(v) is int for v in y) and min(y[S.FREE:])>=0
            pairs=[(i,v) for i,v in enumerate(y) if v]
            for (b,h,k,r,g),row,x in profiles:
                q={'X':x,'pure':int(x>0),'eleven':int(b>=11)}[metric]
                assert len(y)==len(row) and sum(row[i]*v for i,v in pairs)<=S.UNIT*q
        print(metric,len(ys),'prices verified on',len(profiles),'profiles')
    return data


def losses():
    with (ROOT/'Open33.csv').open() as src:
        origins=list(csv.DictReader(src))
    assert len(origins)==514
    states={(int(r['a']),E,D) for r in origins for E in map(int,r['E_values'].split('|'))
            for D in range(E,int(r['D'])+1)}
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'tree'
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'Tree.cpp'),'-o',str(exe)],check=True)
        table={r[:3]:r[3] for r in S.table(exe,24) if r[:3] in states}
    assert set(table)==states
    return table


def bounds(H,a,E,D,L,data):
    for metric in ('X','pure','eleven'):
        yield S.ceil(max(67*y[0]+H*y[1]+a*y[2]+E*y[3]+D*y[4]+y[8]+(29*1336-L)*y[9]
                         for y in data[metric]))


def run():
    assert sys.argv[1:] in ([],['--write'])
    data=prices()
    table=losses()
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow('H a E D X_min pure_min eleven_min'.split())
    for H in range(33,44):
        scores=[]
        for (a,E,D),L in sorted(table.items()):
            if a>67-H:
                continue
            triple=tuple(bounds(H,a,E,D,L,data))
            out.writerow((H,a,E,D,*triple))
            scores.append(triple)
        print(H,len(scores),*map(min,zip(*scores)))
    path=HERE/'BeforeCompletion.csv'
    if '--write' in sys.argv:
        path.write_text(buf.getvalue())
    assert path.read_text()==buf.getvalue()


if __name__=='__main__':
    run()
