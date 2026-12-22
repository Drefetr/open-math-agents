"""Reproduce the loss comparison, centre counts and full histogram transfer."""
import csv
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path

import MixedGraph as joint

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]/'critical_transfer'/'round3'))
import Cap

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
KEY = 'E e D aa u m5 m6 m7'.split()
SHAPES = {'matching': (19,6,0,0), 'path2+edge': (20,4,1,0),
          'path3': (21,2,2,0), 'star': (21,3,0,1)}
PARTS = {3: [(3,), (1,2), (1,1,1)], 2: [(2,), (1,1)], 1: [(1,)], 0: [()]}


def centres(group, part):
    # The extrema need not be attained simultaneously.
    states = {(0,part): (0,0,F(0),F(0))}
    for b, count in enumerate(group):
        for _ in range(count):
            nxt = {}
            for (ex, rem), (l,h,lo,hi) in states.items():
                for s in sorted({0,*rem}):
                    rp = list(rem)
                    if s:
                        rp.remove(s)
                    for d in range(8+b, min(12,13-s)+1):
                        e = ex+d-8
                        if e > 26:
                            continue
                        slots = 13-d-s
                        price = (30,60,60,45,-200)[d-8]-F(51*b,13-d)
                        loss = (690+30*Cap.floor(d)-slots*(60*d-price)
                                -660*(d-8)+51*b-450*s)
                        assert loss >= 0
                        v = min(slots,2)
                        key = (e,tuple(rp))
                        a,b1,c,f = nxt.get(key,(100,-1,10**6,-1))
                        nxt[key] = (min(a,l+v),max(b1,h+v),min(c,lo+loss),max(f,hi+loss))
            states = nxt
    return states[26,()]


def centre_table(out):
    with (out/'Centres.csv').open('w', newline='') as fp:
        w = csv.writer(fp, lineterminator='\n')
        w.writerow('u partition shape K minCapacity27 maxCapacity27 minLoss maxLoss'.split())
        for u, parts in PARTS.items():
            for part in parts:
                assert sum(part) == u
                for name, shape in SHAPES.items():
                    assert sum(shape)==25 and sum(i*z for i,z in enumerate(shape))==6
                    bounds = centres(shape,part)
                    assert bounds[1] <= 50 and bounds[2] >= 0
                    w.writerow([u,'+'.join(map(str,part)) or '0',name,99-u,*bounds])


@cache
def original_differences(f,g,h):
    # Check110's second DP keeps the marked sum, large mixed count and overflow.
    table = {(0,0,0):0}
    m = f+g+h
    for p in (5,)*f+(6,)*g+(7,)*h:
        nxt = {}
        for j in range(max(0,p-m+1),p+1):
            for k in range(j,j+14-p):
                baseline = joint.coarse(k,0,12) if k<=4 else 270+240*(k-4)
                z = joint.coarse(k,j,12)-baseline
                for (a,b,t),v in table.items():
                    key = a+j,b+(k>=4),t+max(0,k-4)
                    if key[1]+key[2]<=6:
                        nxt[key] = min(nxt.get(key,10**6),v+z)
        table = nxt
    return table


def original(key, rows):
    D,u,f,g,h = key
    c = D-20-u
    extra = original_differences(f,g,h)
    best = 10**6
    for H,a,b,d,n,L in rows:
        R=99-u-H
        if R<0 or (not L and R) or (n+L==15 and a+b>=6) or c>3*(f+g+h)+L+R:
            continue
        base=60*a+78*n+270*L+240*R
        for l in range(L+1):
            for r in range(R+1):
                best=min(best,base+extra.get((c,l,r),10**6))
    return best


def tuple_key(v):
    return tuple(int(v[k]) for k in 'D u m5 m6 m7'.split())


def statistics(rows):
    return (len(rows), sum(v['Xmask'].bit_count() for v in rows),
            len(set((v['E'],v['D']) for v in rows)))


def main(out):
    src = HERE.parents[1]/'Survivors.csv'
    assert hashlib.sha256(src.read_bytes()).hexdigest() == '74538709d5a9c828febcf6b42c2ce9e9687df269c4a8739dbd08bac84a762b93'
    with src.open() as f:
        rows = [{k:int(s) for k,s in r.items()} for r in csv.DictReader(f)]
    assert statistics(rows)==(588,16119,78)
    assert len(set(tuple(v[k] for k in KEY) for v in rows))==588
    assert all(v['e']==20 and v['Xmask']>0 for v in rows)
    owned = [v for v in rows if v['aa']==3]
    assert statistics(owned)==(372,9588,78)
    keys = sorted(set(map(tuple_key,owned)))
    assert len(keys)==124
    centre_table(out)
    raw = joint.profiles()
    with (HERE/'MixedGraph.csv').open() as f:
        costs = {tuple_key(v):v for v in csv.DictReader(f)}
    assert sorted(costs)==keys
    profiles = [[],[]]
    for line in (HERE/'Profiles.txt').read_text().splitlines():
        w,w6,w7,w8,*profile = map(int,line.split())
        assert w in (5,6) and [w6,w7,w8]==[11,14,17]
        profiles[w-5].append(tuple(profile))
    assert [len(r) for r in profiles]==[5,1]
    assert all(p[0]==99 and not p[1] and not p[-1] for p in profiles[0])
    assert profiles[1]==[(99,0,0,27,15,0)]
    reasons = {}
    print('u tuples rows Xbits old_pass joint_pass first_pass second_pass final_pass')
    for u in (3,2,1,0):
        tests = [key for key in keys if key[1]==u]
        assert len(tests)==(78,38,6,2)[u]
        assert sum(sum(t[2:])==0 for t in tests)==1
        if u==3:
            assert tests==[(23,3,0,0,0),(28,3,1,0,0)]
        with (out/f'u{u}.csv').open('w', newline='') as f:
            writer = csv.writer(f,lineterminator='\n')
            writer.writerow(('D u m5 m6 m7 c cMinus3m K budget oldMin exactCountsMin '
                             'cycleMin jointMin purePart mixedPart balance mixed_p_j_k '
                             'jointPass firstPass secondPass finalPass certificate').split())
            nums = [0]*4
            for key in tests:
                D,_,a,b,h = key
                c,m,K = D-20-u,a+b+h,99-u
                assert (m==c==0) or (m>0 and c>=3*m+2)
                data = costs[key]
                cap,coarse,cycle,z = (int(data[k]) for k in ('cap','coarse','cycle','cost'))
                assert cap==2916-450*u
                old = original(key,raw)
                assert old<=cap and old<=coarse<=cycle<=z
                pure = sum(joint.price(i)*n for i,n in enumerate(json.loads(data['pure'])))
                assert sum(j for p,j,k in json.loads(data['mixed']))==c
                passes = [joint.solve(*key,p) for p in profiles]
                assert all(bool(t)==(u==0 and m==0) for t in passes)
                if passes[1]:
                    joint.verify(key,profiles[1],passes[1])
                    # Every three sharing a centre extend to six with at most
                    # 12 contacts reaching at most 10. Thus at most two per centre.
                    assert 2*passes[1].pure[2] > 25*2
                reason = ('MixedGraph' if z>cap else 'K' if u else
                          'marked' if m else 'centre')
                reasons[key]=reason
                flags = [int(z<=cap),int(bool(passes[0])),int(bool(passes[1])),0]
                nums = [x+y for x,y in zip(nums,flags)]
                writer.writerow([*key,c,c-3*m,K,cap,old,coarse,cycle,z,pure,z-pure,
                                 cap-z,data['mixed'],*flags,reason])
        part = [v for v in owned if v['u']==u]
        print(u,len(tests),*statistics(part)[:2],len(tests),*nums)
    surviving = []
    with (out/'Projection.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(KEY+['inputXmask','jointXmask','retainedXmask','certificate'])
        for v in rows:
            initial=v['Xmask']
            why=reasons[tuple_key(v)] if v['aa']==3 else 'untested'
            mid=0 if why=='MixedGraph' else initial
            final=initial if why=='untested' else 0
            assert final & ~mid == mid & ~initial == 0
            w.writerow([*(v[k] for k in KEY),initial,mid,final,why])
            if final:
                surviving.append(v)
    assert statistics(surviving)==(216,6531,51)
    for e in (16,18,20):
        print('E',e,'before / after',statistics([v for v in rows if v['E']==e]),
              statistics([v for v in surviving if v['E']==e]))
    print('Total rows, X bits, (E,D) pairs',statistics(rows),'->',statistics(surviving))
    print('Retained by B',sorted(Counter(v['aa'] for v in surviving).items()))


if __name__=='__main__':
    main(Path(sys.argv[1]))
