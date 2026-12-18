"""Regenerate the late-contact intersection at the round-one baseline."""
import csv
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'integration'))
from family import read33, screen, prices_by_count

def rows(name):
    with (ROOT/'active_contacts'/(name+'.csv')).open() as f:
        for r in csv.DictReader(f):
            yield {k:int(v) for k,v in r.items()}
caps={(v['H'],v['a']):v for v in rows('joint')}
floors={(v['H'],v['a'],v['E']):v['X_min'] for v in rows('excess')}

def intersect(source):
    roster=read33()
    with open(source) as f:
        for line in f:
            z=json.loads(line)
            h,a,E,e,D=(z[k] for k in ('H','a','E','e','D'))
            if h<42:continue
            c=caps[h,a]
            if E>c['E_max'] or e>c['e_max'] or D>c['D_max'] or D-E>c['Dextra_max']:continue
            if e-E>2*c['extraAA_max']:continue
            z['X'][0]=max(z['X'][0],c['X_min'],floors[h,a,E])
            z['P'][0]=max(z['P'][0],c['P_min'])
            for b in ('11','12','13'):
                k=b+('_max' if b=='13' else '_min')
                z['pure']['pop'+k]=(min if b=='13' else max)(c['P'+k],z['pure']['pop'+k])
            xs=screen(z,roster)
            if not xs:continue
            n,lo,hi=zip(*xs)
            p=z['pure']
            yield (h,a,z['r'],E,e,D,z['j'],(e-E)//2,z['Wmin'],z['Qmin'],
                   min(lo),max(hi),*z['P'],p['pop11_min'],p['pop12_min'],max(n),
                   z['defect_mask'],z['slack_mask'],*z['K_range'])

header='H a r E e D j i W Q xlo xhi plo phi b11 b12 b13max defects slacks klo khi'.split()

def benchmark():
    vals=json.loads((ROOT/'integration'/'profile43.json').read_text())['counts']
    assert vals==[[5,8,8,0,8,5,8],[4,9,9,0,9,4,12],[3,10,10,0,10,3,4],
                  [11,0,0,2,0,9,28],[11,0,0,3,0,8,14],[12,0,0,2,0,10,1]]
    n,x,d,w,m=next(p for p in prices_by_count(43,24,20,20,0,0) if p[0]==0)
    assert x>=87 and d>=1 and w>=43 and m>=42,(n,x,d,w,m)
    assert sum(t[-1] for t in vals if not t[2] and t[3]+t[4]<=2)==29
    print('Benchmark passes the aggregate family prices, fails 29 <= 27')

if __name__=='__main__':
    data=sorted(intersect(sys.argv[1]))
    assert len(data)==len(set(data))
    for h,expected in ((43,(103,3,195)),(42,(468,12,2386))):
        R=[r for r in data if r[0]==h]
        stats=(len({(r[1],r[3],r[5]) for r in R}),len({(r[1],r[3]) for r in R}),len(R))
        print(h,*stats)
        assert stats==expected
    assert any(r[:6]==(43,24,0,20,20,20) and r[10]<=87<=r[11] for r in data)
    with open(sys.argv[2],'w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(header)
        out.writerows(data)
    benchmark()
