"""Intersect live round-four decisions on full v3 keys before projecting."""
from pathlib import Path
import csv, gzip
from collections import Counter
from Projection import ROOT, V3, KEY, histograms, save, union, measure
from Audit110 import RATES, mixed, INF, base

HALL=ROOT/'hall/edge110'
STREAM=HALL/'round4'

def cuts(name,source):
    found={}
    with (STREAM/name/'Cuts.csv').open() as f:
        for row in csv.DictReader(f):
            key=tuple(int(row[n]) for n in KEY.split())
            before=int(row.get('input_Xmask',row.get('Xmask')))
            retained=int(row['retained_Xmask'])
            assert key not in found and before==source[key] and not retained & ~before
            E,e,D,B,u,f,g,h=key
            assert e==20 and 16<=E<=20
            if name=='four_bare':
                assert retained==(0 if B==4 else before)
                if B==4 and f+g+h:
                    c=D-e-u
                    assert int(row['mixed_lower'])>int(row['mixed_budget'])==1698-450*u
                    if not u:
                        assert 1170+102*c-168*(f+g+h)+300*(f+g+h==1)>1698
                    else:
                        assert f+g+h==1 and c in (5,6)
                        assert min(78*(14-k)+300+max(102*c-90,210*k-690)
                                   for k in range(c,14))>1248
            elif name=='pure':
                assert retained==(0 if B<=2 else before)
                if B<=2:
                    assert D==e+u and not (f+g+h) and u in (0,1)
                assert not int(row['after_priority']) & ~before
                assert not int(row['after_price']) & ~int(row['after_priority'])
                assert not retained & ~int(row['after_price'])
            else:
                raise AssertionError(name)
            found[key]=retained
    assert found.keys()==source.keys()
    return found

def prices(out):
    data={}
    for B,size in ((2,237),(3,1689)):
        lines=(out/f'w{B}').read_text().splitlines()
        assert len(lines)==len(set(lines))==size
        for raw in lines:
            H,a,b,d,t,L=map(int,raw.split()[1:])
            assert H==b+2*d+3*t+4*L and a+b+d+t+L==42 and t+L>=15
            if t+L==15 and a+b>=6:
                continue
            for R in range(min(109-2*B-H,9*L)+1):
                table=data.setdefault((B,H+R),{})
                table[L,R]=min(table.get((L,R),INF),60*a+78*t+base(4)*L+240*R)
    return data

def structural(key,weights):
    E,e,D,B,u,f,g,h=key
    seq=(7,)*h+(6,)*g+(5,)*f
    m=len(seq)
    c=D-e-u
    K=125-e-2*B-u
    assert e in (16,18,20) and (not m)==(not c)
    assert m!=1 or c==sum(seq)
    cap=19770+102*B-660*(e+2*B)-450*u-300*(m==1)
    for rate in RATES:
        s,t=rate
        if s*(K-84)+t*15*(B<=4)+mixed(seq,m,c,rate)>cap:
            return 'rate25'
    if B in (2,3):
        for (L,R),v in weights.get((B,K),{}).items():
            if v+mixed(seq,m,c,None,L,R)<=cap:
                break
        else:
            return 'profile25'
    return 'keep'

def integrate(out):
    start=histograms(V3/'Hist42.csv.gz')
    source=histograms(HALL/'Survivors.csv')
    with gzip.open(out/'Masks42.csv.gz','rt') as f:
        rows={tuple(int(r[n]) for n in KEY.split()):r for r in csv.DictReader(f)}
    assert rows.keys()==start.keys()
    base_masks={k:int(row['retained_Xmask']) for k,row in rows.items()}
    current={k:x for k,x in base_masks.items() if x}
    assert {k:x for k,x in current.items() if k[1]==20}==source
    why={k:r['reason'] for k,r in rows.items()}
    def log(stage):
        layer={k:x for k,x in current.items() if k[1]==20}
        print(stage,measure(current),'e20',measure(layer))
        with (out/'Stages42.csv').open('a',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            for e in ('all',16,18,20):
                for E in ('all',16,18,20):
                    group={k:x for k,x in current.items() if e in ('all',k[1]) and E in ('all',k[0])}
                    if group:w.writerow((stage,E,e,*measure(group)))
    for name in ('four_bare','pure'):
        delta=cuts(name,source)
        for k,mask in delta.items():
            if k not in current:continue
            if current[k]&~mask:
                current[k]&=mask
                why[k]=name
                if not current[k]:del current[k]
        log(name)
    weights=prices(out)
    for k in list(current):
        reason=structural(k,weights)
        if reason!='keep':
            why[k]=reason
            del current[k]
    log('joint')
    assert measure(current)==(105,196,9798,220986,6390,79,139,265,10)
    live20={k:x for k,x in current.items() if k[1]==20}
    assert measure(live20)==(78,78,369,9504,2394,85,132,3,0)
    assert {k[3] for k in live20}=={3} and len({k[2:] for k in live20})==123
    assert Counter(k[4] for k in live20)=={0:234,1:114,2:18,3:3}
    pure={k:x for k,x in live20.items() if not sum(k[5:])}
    assert {(k[0],k[4]) for k in pure}=={(E,u) for E in (16,18,20) for u in range(4)}
    assert len(pure)==12 and sum(x.bit_count() for x in pure.values())==501
    print('first failure or retained',sorted(Counter(why.values()).items()))
    def ledger():
        for k,x in sorted(start.items()):
            y=current.get(k,0)
            assert x==int(rows[k]['input_Xmask']) and not y&~base_masks[k] and not base_masks[k]&~x
            assert bool(y)==(why[k] in ('pass110','carry'))
            yield *k,x,base_masks[k],y,why[k]
    save(out,'Masks42.csv.gz',KEY+' input_Xmask baseline_Xmask retained_Xmask reason',ledger())
    final=union(current)
    save(out,'Exact42.csv','E e D Xmask',((*k,x) for k,x in sorted(final.items())))
    return final
