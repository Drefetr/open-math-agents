"""Omit redundant marked edges after a pure-root deletion at reduced H=33."""
import csv
import io
import sys
import json
from itertools import product
from Complete import exact, HERE, compute
from No14 import P


def links():
    catalogue=P.links()
    assert sorted(sum(map(len,g))//2 for g in catalogue if len(g)==8)==[10,10,10,11,11,12,12]
    nine=[g for g in catalogue if len(g)==9 and sum(map(len,g))<=20]
    assert len(nine)==1 and sorted(map(len,nine[0]))==[2]*8+[4]
    # Forbidden labels on a light neighbour of a nine by No13.
    assert max(P.PRICE[2])==77 and max(P.PRICE[4][3:])==194
    assert 488+1680-104*10-8*77-194==318
    # For the larger centres, price at most 77 per position plus
    # 133 for each unit of link degree above two.
    for d in (2,3,4):
        assert max(P.PRICE[d])<=77+133*(d-2)
    for d in (10,11):
        assert 488+1680*(d-8)-104*(d+1)-77*d-2*133>1280
    for delta,bad in product(range(1,7),range(6)):
        if 312*delta+318*bad<=1592:
            assert delta+bad<=5
    # Ramsey bounds up to R(3,4) by the elementary odd-order argument.
    assert 3*9%2==1


def model(U):
    M=exact(U,0,True)
    M.rhs['ub']=-U
    M.eq.add('ub')
    for v,z,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,j,s=v
            if f:continue
            assert b==d and r==b-t
            p=b,t,0,1
            if b>=10:
                F=(50+int(t>6),36+int(t>6),25,13)[b-10]
                c['purefloor',p]=-(2*(34-r)-F)
                c['pairfloor',p]=-(2*(34-r)-2*(17,8,3,0)[b-10])
            if r:
                L=max(0,2*r-5)
                gain=2*sum(L>=i for i in (1,3,6,9))
                c['root',p]-=gain
                c['allHigh']-=gain
        if v[0]=='bare':
            for p,y in (v[1:],v[1:][::-1]):
                if p[0]>=10 and p[3]:
                    r=y[0]-y[1]
                    c['purefloor',p]+=r
                    c['pairfloor',p]+=r+min(r,14-p[0])
    M.keys=sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=lambda x:(x not in M.eq,str(x)))
    return M


def narrowed():
    # At a=34 no promotion is possible from 33, on either side.
    for name in ['Original','Routes','States']:
        with (HERE/(name+'.csv')).open() as source:
            data=list(csv.DictReader(source))
        out=io.StringIO()
        w=csv.DictWriter(out,fieldnames=list(data[0]),lineterminator='\n')
        w.writeheader()
        kept=0
        for row in data:
            if name=='Routes':
                if row['H']=='33':continue
                assert int(row['promoted'])>=1
                kept+=1
            else:
                if row['outcome']=='open':
                    if name=='Original' and row['a']=='34':
                        assert row['H1']=='33'
                        row.update(outcome='Omit',E='',H1='',m='',m0='')
                    elif name=='States' and row['H']=='33':
                        row['outcome']='Omit'
                    else:
                        if name=='Original':assert '33' not in row['H1'].split('|')
                        kept+=1
            w.writerow(row)
        assert kept==dict(Original=165,Routes=782,States=255)[name]
        dest=HERE/(name+'2.csv')
        if '--write' in sys.argv:dest.write_text(out.getvalue())
        assert dest.read_text()==out.getvalue()
        print(name,kept)


def replay():
    links()
    prices=json.loads((HERE/'Omit.json').read_text())
    for U in (1370,1366,1362):
        vals=compute(model(U),prices[str(U)])
        assert set(vals)=={(34,18,d) for d in range(18,26)}
        print('Width',U,'maximum numerator',max(vals.values()),flush=True)
        assert max(vals.values())<0
    narrowed()


if __name__=='__main__':
    replay()
