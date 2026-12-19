"""Complete-mask transfer against the independent integration/round5 baseline."""
from collections import Counter
import csv
from functools import lru_cache
from pathlib import Path
import sys

import Family
import Single

PRICES = Family.prices()
KEY = 'H a E D e j'


def options(r, gap):
    if r == 0:
        yield 0,0
    for c in range(5,gap+1):
        if r == 1 or (r == 0 and c <= 7):
            yield c,1-r
        if c >= 9:
            yield c,2-r


@lru_cache(None)
def test(H,a,E,D,e,X):
    r = 67-a-H
    evidence = []
    for c,m in options(r,D-e):
        u = D-e-c
        case = (H,a,E,D,e,X,c,m)
        v,i = max((Family.margin(case,p),i) for i,p in enumerate(PRICES))
        if v>0:
            evidence.append((c,m,u,'family'+str(i),v,Family.SCALE))
            continue
        if r == 0 and m <= 1 and (E <= 22 or a==26 and E==24):
            v = min(Single.margin(a,e,u,X,c,b)
                    for b in (range(6,14-c) if c else [0]))
            if v>0:
                evidence.append((c,m,u,'mixed' if c else 'single',v,a))
                continue
        if a==27 and E==24 and r==c==0:
            v = Single.margin(a,e,u,X,partial=True)
            if v>0:
                evidence.append((c,m,u,'partial27',v,26))
                continue
        return None
    assert evidence
    return evidence


def stats(masks):
    return (len(masks),len({k[:4] for k in masks}),len({k[:3] for k in masks}),
            sum(x.bit_count() for x in masks.values()))


def full(read,table):
    old = {}
    for *key,mask in read('round5/Records.csv.gz',KEY+' retained_Xmask'):
        if mask:
            old[tuple(key)] = mask
    assert stats(old) == (34689,5686,355,422877)
    current, changes, proofs = {}, [], []
    for k,x in sorted(old.items()):
        H,a,E,D,e,j = k
        y = x
        if j>1 and (E <= 22 or a==26 and E==24):
            y = 0
            label = 'all_singletons'
            ref = 'Single.md'
        elif a>=26 and D-e<=11 and 0<=67-H-a<=2:
            label = 'shared_contacts'
            ref = 'WideProof.csv.gz'
            todo=x
            while todo:
                bit=todo & -todo
                todo-=bit
                X=bit.bit_length()-1
                proof=test(H,a,E,D,e,X)
                if proof:
                    y-=bit
                    proofs.extend((*k,X,*p) for p in proof)
        if y:
            current[k]=y
        if x!=y:
            assert 0 <= y < x and not y & ~x
            changes.append((*k,x,y,label,ref))
    print('Full record counts',stats(old),'to',stats(current))
    print('Changed records',Counter(row[-2] for row in changes))
    print('Bit losses',Counter(why for *k,x,y,why,ref in changes for _ in range((x-y).bit_count())))
    print('Charged branches',len(proofs))
    print('Per X',[(X,sum((x>>X)&1 for x in old.values()),
                    sum((x>>X)&1 for x in current.values())) for X in range(77,91)])
    for i in (0,1):
        print('Full floors',i,{z:min((x&-x).bit_length()-1 for k,x in current.items()
                                   if k[i]==z) for z in sorted({k[i] for k in current})})
    assert not any(x & ((1<<80)-1) for x in current.values())
    assert sum((x>>80)&1 for x in current.values()) == 83
    table('Intake.csv',KEY+' input_Xmask retained_Xmask reason certificate',changes)
    table('WideProof.csv.gz',KEY+' X c m u price numerator denominator',proofs)
    return old,current


def signed(old,current,table):
    # Import the reviewed common-support join under its own path.
    sys.path.insert(0,str(Path('integration/round5').resolve()))
    import importlib.util
    spec = importlib.util.spec_from_file_location('routes5', 'integration/round5/Signed.py')
    S = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(S)
    red={k:(S.first(x),S.last(x),(x>>67)&16383) for k,x in old.items()}
    masks={k:current.get(k,0) for k in old}
    before={r.transport:r for r in S.rows(S.V3/'Paired3.csv.gz')}
    after={r[0]:r for r in S.rebuild(red,masks,S.losses(),*S.inputs(),updating=True)}
    assert after.keys()<=before.keys()
    changes=[]
    for t,v in before.items():
        w=after.get(t)
        if w:
            assert w[:11]==v[:11]
            assert min(w[11],w[13])>=81
        new = w[-5:] if w else (0,)*5
        assert all(not x & ~y for x,y in zip(new,v[-5:]))
        if new != v[-5:]:
            changes.append((t,v.id,*(x^y for x,y in zip(new,v[-5:]))))
    for group in [before,after]:
        print('Full signed routes, IDs, bits',len(group),len({v[1] for v in group.values()}),
              [sum(v[j].bit_count() for v in group.values()) for j in range(-5,0)])
    assert (len(after),len({v[1] for v in after.values()}),len(changes)) == (53860,92,10623)
    assert [sum(v[j].bit_count() for v in after.values()) for j in range(-5,0)] == [
        896498,687365,1695871,1778165,3178693]
    print('Signed changed',len(changes),'routes on',len({v[1] for v in changes}),'IDs')
    table('LiveSigned.csv.gz','transport id removed_z0mask removed_t0mask removed_Xmask removed_reverseXmask removed_sumMask',changes)
