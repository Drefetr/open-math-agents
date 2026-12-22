"""Exact certificate for Pure.md and Deficient.md. Floor and exchange
functions adapted from hall/edge111/Verify.py. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from functools import cache
from itertools import product, combinations, combinations_with_replacement as multisets
from pathlib import Path
import sys
import json

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
TABLE = {8:(17,(21,40)),9:(13,(18,26,30)),10:(8,(24,30,33,35)),
         11:(5,(22,26)),12:(2,()),13:(0,())}
P = {8:1,9:2,10:2,11:F(3,2),12:-7}
TYPES = [(d,b) for d in P for b in range(d-8+1)]

UNIT = F(11,4)
BUDGET = 43-15*UNIT

@cache
def floor(d,extra=0,private=0):
    top,caps = TABLE[d]
    scores = []
    for z in range(top-extra+1):
        i = top-z-extra
        q = 42-z
        C = caps[i] if i<len(caps) else d*min(5,14-d)
        scores.append(q+max(q,2*q-C+private))
    return min(scores,default=1000)

@cache
def gain(d,parts):
    # parts contain partner exterior degrees and categories free/private/unused
    free = sorted(t for t,c in parts if c==0)
    a = sum(c==1 for t,c in parts)
    best = floor(d,len(free),a if d>=9 else 0)
    for i in range(1,min(13-d,len(free))+1):
        hit = free[:i]
        saving = max(i-1,max(hit)-(14-d-i))
        best = max(best,floor(d+i,0,a)-2*sum(hit)+saving)
    if d==8 and free==[5,5]: best=max(best,57)
    return best-floor(d)

def configurations(row):
    k = len(row)
    base = 2-F(11,4)*(k==3)-sum(P[d] for d,b in row)
    if k==1:
        yield ((row[0][0],1,0,0),),base
        return
    # Loss >=9 needs no payment and exceeds the saturated budget.
    assert base+9 > BUDGET
    pairs = list(combinations(range(k),2))
    D = sum(d for d,b in row)
    for hs in product(range(9),repeat=len(pairs)):
        loss = sum(hs)
        if loss>8 or D-loss>25-k:
            continue
        # t common to all three. Pair-only cells have sizes h_ij - t.
        for t in range(1+min(hs) if k==3 else 1):
            if D-loss+t>25-k:
                continue
            if any(sum(h for h,e in zip(hs,pairs) if i in e)-t>d
                   for i,(d,b) in enumerate(row)):
                continue
            # h=1 bits specify the blocked direction, if any.
            # At k=2,h=2 select a guaranteed private direction.
            choices = [(0,1,2) if h==1 else (1,2) if k==2 and h==2 else (0,)
                       for h in hs]
            for blocks in product(*choices):
                parts = [[] for _ in row]
                used = [0]*k
                for (i,j),h,mask in zip(pairs,hs,blocks):
                    for v,x,bit in [(i,j,1),(j,i,2)]:
                        p,b = row[x]
                        if h==1 and mask&bit:
                            used[x] += 1
                        if h==0 or (h==1 and not (mask&bit)):
                            kind = 0
                        elif h==1 or (h==2 and (b<=1 or (k==2 and mask&bit))):
                            kind = 1
                        else:
                            kind = 2
                        parts[v].append((13-p,kind))
                if any((int(bool(u)) if t else u)>b for u,(d,b) in zip(used,row)):
                    continue
                keys = []
                cost = base+loss
                for i,(d,b) in enumerate(row):
                    g = gain(d,tuple(parts[i]))
                    assert g>=0
                    cost += F(g,13-d)
                    keys.append((d,k,g,int(k==2 and not loss)))
                yield tuple(sorted(keys)),cost


def local():
    assert [floor(d) for d in TABLE] == [52,63,75,84,96,113]
    for d in P:
        assert (13-d)*(2*d-P[d])+22*(d-8)-floor(d)==23
        assert d-P[d]>=7 and 2*d-P[d]>=15
        assert all(floor(d,h)<=floor(d,h+1) for h in range(13-d))
    assert 25*23+42*2-22*28==43
    assert 9+9+10-25==3
    for k in range(4,14):
        assert 8*k-23>=(k-2)*UNIT and 8*k-23-UNIT>BUDGET
    out = {}
    for k in (1,2,3):
        tested = 0
        for row in multisets(TYPES,k):
            if sum(b for d,b in row)>4:
                continue
            for keys,cost in configurations(row):
                assert cost>=0,(row,keys,cost)
                tested += 1
                if cost<=BUDGET:
                    out[keys] = min(cost,out.get(keys,cost))
        print('pure k',k,'patterns',tested)
    assert 43-15 < (96-2*42)*UNIT
    print('deficient pure charge',(96-2*42)*UNIT,'budget',43-15)
    return out


def saturated(rows):
    assert BUDGET==F(7,4)<min(2,UNIT)
    assert [(i,j) for i in range(28) for j in range(28)
            if i+j==27 and i+2*j+3*15==97]==[(2,25)]
    data = json.loads(Path(__file__).with_name('Prices.json').read_text())
    a = list(map(F,data['centre']))
    x = {tuple(map(int,key.split())): F(val) for key,val in data['incidence'].items()}
    assert set(x)=={key for keys in rows for key in keys}
    for keys,cost in rows.items():
        assert sum(x[key] for key in keys)<=cost,(keys,cost)
    tested = 0
    for d in P:
        t = 13-d
        opts = sorted(key for key in x if key[0]==d)
        for group in multisets(opts,t):
            one = sum(k==1 for _,k,g,z in group)
            if one>2:
                continue
            two = sum(k==2 for _,k,g,z in group)
            zeros = sum(z for _,k,g,z in group)
            r = max(max(key[2] for key in group),floor(d,(zeros+1)//2)-floor(d))
            margin = r-F(sum(key[2] for key in group),t)
            assert margin>=0
            if margin>BUDGET:
                continue
            tested += 1
            assert margin+sum(x[key] for key in group)>=a[0]+(d-8)*a[1]+one*a[2]+two*a[3],group
    assert (len(rows),len(x),tested)==(146,46,3273)
    lower = 25*a[0]+28*a[1]+2*a[2]+50*a[3]
    assert lower==F(115,36)>BUDGET
    print('exterior rows',len(rows),'keys',len(x),'centre tests',tested)
    print('saturated pure lower',lower,'budget',BUDGET,'gap',lower-BUDGET)


if __name__ == '__main__':
    rows = local()
    if '--deficient' not in sys.argv:
        saturated(rows)
