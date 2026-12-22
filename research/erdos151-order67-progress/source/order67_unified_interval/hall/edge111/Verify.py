"""Exact verifier. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from functools import cache
from itertools import product, combinations, combinations_with_replacement as multisets
from pathlib import Path
from collections import Counter
import json

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
DATA = json.loads(Path(__file__).with_name('Prices.json').read_text())
SHAPES = [(19,6,0,0),(20,4,1,0),(21,2,2,0),(21,3,0,1)]
TABLE = {8:(17,(21,40)),9:(13,(18,26,30)),10:(8,(24,30,33,35)),
         11:(5,(22,26)),12:(2,()),13:(0,())}
P = {8:1,9:2,10:2,11:F(3,2),12:-7}
TYPES = [(d,b) for d in P for b in range(min(d-8,3)+1)]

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
        yield (( *row[0],1,0,0),),base,0,False
        return
    bare = 2*int(any(b for d,b in row))
    # All losses >=9 use zero gains. No double-block charge needed.
    yield tuple((d,b,k,0,bare if k==2 else 0) for d,b in row),base+9,0,False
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
            for blocks in product(*[range(4) if h==1 else (0,) for h in hs]):
                parts = [[] for _ in row]
                used = [0]*k
                double = set()
                for (i,j),h,mask in zip(pairs,hs,blocks):
                    if mask==3:
                        double.update((i,j))
                    for v,x,bit in [(i,j,1),(j,i,2)]:
                        p,b = row[x]
                        if mask&bit:
                            used[x]+=1
                        c = 0 if h==0 or (h==1 and not mask&bit) else (
                            1 if h==1 or (h==2 and b<=1) else 2)
                        parts[v].append((13-p,c))
                if any((int(bool(u)) if t else u)>b for u,(d,b) in zip(used,row)):
                    continue
                # Multiple blocks can only occur on the three leaves of a star.
                keys = []
                cost = base+loss
                for i,(d,b) in enumerate(row):
                    g = gain(d,tuple(parts[i]))
                    cost += F(g,13-d)
                    flag = 5 if i in double else (bare+int(not loss) if k==2 else 0)
                    keys.append((d,b,k,g,flag))
                yield tuple(keys),cost,sum(row[i][1] for i in double),k==3 and D-loss==22

@cache
def edges(s):
    out = {}
    for k in (1,2,3):
        for row in multisets(TYPES,k):
            counts = Counter(b for d,b in row)
            if sum(b for d,b in row)>3 or any(n>SHAPES[s][b] for b,n in counts.items()):
                continue
            for keys,c,w,tight in configurations(row):
                if w:
                    if not s or (w!=(3 if s==2 else 2) and not (s==3 and w==3)):
                        continue
                    c += [0,1 if tight else F(3,4) if k==2 else F(1,4),F(1,2),1][s]
                assert c>=0,(row,keys,c)
                keys = tuple(sorted(keys))
                out[keys] = min(c,out.get(keys,c))
    return out

def verify(N,s):
    raw = DATA[str(N)+str(s)]
    a = list(map(F,raw['local']))
    assert not a[7]
    x = {tuple(map(int,key.split())):F(v) for key,v in raw['incidences'].items()}
    for keys,c in edges(s).items():
        assert sum(x[u] for u in keys)<=c,(N,s,keys,c)
    tested = 0
    for d,b in TYPES:
        if not SHAPES[s][b]:
            continue
        t = 13-d
        entries = [(k,g,z,v) for (p,h,k,g,z),v in x.items() if (d,b)==(p,h)]
        # r need only be tested at the least admissible value for each list.
        thresholds = {g for k,g,z,v in entries}|{floor(d,i)-floor(d) for i in range(t+1)}
        for r in thresholds:
            by = {}
            for k,g,z,v in entries:
                if g>r:
                    continue
                pattern = (k==1,k==2,k==2 and z in (1,3),k==2 and z>=2)
                cost = v+F(r-g,t)
                by[pattern] = min(cost,by.get(pattern,cost))
            for group in multisets(by,t):
                one,two,zeros,bare = map(sum,zip(*group))
                if one>=2 or (one and bare):
                    continue
                if N==15 and one+two>=3 and (one or bare):
                    continue
                distinct = (zeros if (N==15 and two>=3) or bare==two else
                            (zeros+1)//2 if N<=16 else int(zeros>0))
                if r<floor(d,distinct)-floor(d):
                    continue
                tested+=1
                assert sum(by[q] for q in group)>=a[b]+one*a[4]+two*a[5]+(d-8)*a[6],(N,s,d,b,r,group)
    for empty in range((N-13)//2+1):
        one = N-13-2*empty
        two = 55-2*N+empty
        lower = sum(u*v for u,v in zip(a,SHAPES[s]+(one,two,28)))
        budget = 43-F(11,4)*N-2*empty+[0,3 if N==15 else 4,3,4][s]
        assert lower>budget,(N,s,empty,lower,budget)
        if not empty:
            print(N,s,len(edges(s)),tested,lower,budget,lower-budget)

assert [floor(d) for d in TABLE]==[52,63,75,84,96,113]
for d in P:
    assert (13-d)*(2*d-P[d])+22*(d-8)-floor(d)==23
    assert d-P[d]>=7
assert 25*23+42*2-22*28==43
assert 4*8-23-F(11,4)>43-F(11,4)*15+4
assert 43-F(11,4)*18+4<0
for N in (15,16,17):
    for s in range(4):
        verify(N,s)
