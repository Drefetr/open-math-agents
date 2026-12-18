"""Actual signed pure excess on the original 33 highs at all cut sizes."""
from collections import defaultdict
import csv
from pathlib import Path
import Canonical as K
import Universal as U
from BeforeCompletion import S


def large():
    # Sparse integer price over Canonical followed by three incidence rows.
    y={0:-136940886,2:11337718,3:2610136,4:4367814,6:2610136,
       9:240619,16:5351,26:31969,27:10660,42:7207,53:1655,
       95:6101356,96:587234,99:787157,100:9788008,101:587234}
    assert all(v>=0 for i,v in y.items() if i>=S.FREE)
    count=0
    for (b,h,k,r,g,p,n),row in K.columns():
        b0=b-p
        assert len(row)==99
        special=int(h==0 and b==11 and b0<=7)
        row.extend([-int(k>0)*(p+n),n*int(h>0)-special,p*int(h>0)-special])
        q=max(0,b-9)*int(b0>=6)
        assert sum(v*row[i] for i,v in y.items())<=S.UNIT*q
        count+=1
    print('Large cut price verified on',count,'columns')
    def price(a,E,D,d0,L):
        return S.ceil(67*y[0]+a*y[2]+E*y[3]+D*y[4]+(29*1336-L)*y[9]
                      +33*y[95]-(d0-E-11)*y[99])
    return price


def local_count():
    # Same peeling allowance as Universal, using a fixed 574 baseline.
    for (b,h,k,r,g,p,n),row in K.columns():
        if k:
            continue
        w=2*b+h
        q=29*w-S.PENALTY[w]
        if h:
            assert q+48*n-574+int(h==5)+21*max(h-6,0)<=-5*row[6]
        else:
            count=int(b-p>=8)
            fee=48*int(b>=11)+44*int(b>=12)+44*int(b==13)
            refund=574-q if b<=9 else 0
            if b>=11 and not count:
                assert b==11 and n==2 and p>=4
            assert q-574==fee*count-refund+48*int(b>=11 and not count)
            assert fee<=136*int(b>=11)
            assert q<=522+188*int(b>=10)


def run():
    local_count()
    price=large()
    for h in range(5,14):
        for d0 in range(h,14):
            for n in range(d0-h+1):
                w=2*(d0-n)-h
                assert 29*w-S.PENALTY[w]+48*n<=598
    loss=U.Z.B.losses()
    with (Path(__file__).resolve().parent/'Incidence25.csv').open() as src:
        remove={tuple(int(r[k]) for k in ('a','e','D')) for r in csv.DictReader(src)
                if r['outcome']=='excluded'}
    relevant=set()
    joint=defaultdict(list)
    small=defaultdict(list)
    big=defaultdict(list)
    with (U.Z.B.ROOT/'Open33.csv').open() as src:
        for row in csv.DictReader(src):
            a,e0,d0=(int(row[k]) for k in ('a','e','D'))
            for E in map(int,row['E_values'].split('|')):
                if E<16:
                    continue
                for D in range(E,d0+1):
                    L=loss[a,E,D]
                    if min(D-E,d0-e0)>=11:
                        y=price(a,E,D,d0,L)
                        big[a].append(y)
                        if (a,e0,d0) not in remove:
                            relevant.add((a,e0,d0))
                            assert a>=30 and y>=71
                    for e in range(E,min(e0,D)+1,2):
                        for m in [0,*range(5,min(D-e,d0-e0)+1)]:
                            t=min(D-e-m,d0-e0-m)
                            if m==0:
                                t=min(t,d0-D,(d0-e0)//2)
                            req=29*1336-L+29*(2*D-e)-34*m-48*t-522*a-574*(67-a)
                            assert req>=48*33+U.C[a-24]+max(0,24*m-44)
                            joint[a].append((req+135)//136)
                            if m<=10:
                                mixed=int(m>0)+int(m>=9)
                                assert req+5*m+52*33-76*mixed>188*17
                            if m==0 or m>10:
                                continue
                            c=29*1336-L+29*(2*D-e-m)-48*t-522*a-622*33-574*(34-a)
                            small[a].append(U.minimum(c-72*(1+int(m>=9))))
    assert set(small)==set(range(24,35)) and set(big)==set(range(25,35))
    s=[min(small[a]) for a in range(24,35)]
    b=[min(big[a]) for a in range(25,35)]
    assert s==[67,66,68,69,70,71,72,73,76,77,78]
    assert b==[65,67,68,69,71,72,73,76,77,78]
    assert all(min(x,z)>=U.minimum(c) for x,z,c in zip(s,[100]+b,U.C))
    j=[min(joint[a]) for a in range(24,35)]
    assert j==[12,12,12,12,13,13,13,14,15,15,15]
    assert len(relevant)==6
    print('At least 18 original highs reach ten, large-cut triples',len(relevant))
    print('Original eights or above reaching eleven',*j)
    print('Five to ten',*s)
    print('Eleven or more',*b)


if __name__=='__main__':
    run()
