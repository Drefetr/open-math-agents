"""Integer replay, order 29 and 129 edges, prescribed paths."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

root = next(p for p in Path(__file__).resolve().parents if p.name=='order67_unified_interval')
sys.path[:0] = [str(root/'simultaneous_selection/round5'),str(root/'critical_transfer/round5')]
from PathRank import gain
from Path26 import bound

def fee(k,i):
    if k==8 and i==2:
        # f=6 W neighbours, t≤16 and h the sum of the two path codegrees.
        assert max(bound(6,h,16) for h in range(13))==2208
        return 2208
    return gain(k,i)

def score(K):
    return sum(fee(k,i)+1524*(8-k) for k,i in zip(K,(1,2,1)))

for i in (1,2):
    q=[fee(k,i) for k in range(6-i,12)]
    assert q==sorted(q) and max(y-x for x,y in zip(q,q[1:])) < 1524

cases=[(4,24,8),(4,26,12)]
cases.extend((r,drop,3*r) for r,drop in enumerate([26,28,28,28,28],5))
gaps=[]
for r,drop,cap in cases:
    lower=760*(29-r-3)+312
    upper=1524*(26-drop)+max(score(K) for K in product(range(5,12),range(4,12),range(5,12))
                             if 24-sum(K)<=cap)
    assert lower>upper
    gaps.append(lower-upper)
print('Path129 gaps at r=4…9',gaps)

def bits(v):
    while v:
        yield (v&-v).bit_length()-1
        v&=v-1

def check(seeds):
    assert sha256(seeds).hexdigest()=='8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    skips=0
    tests=Counter()
    ok=Counter()
    for line in seeds.splitlines():
        d,*m=map(int,line.split())
        G=m[:d]
        heavy,_,f,n,*paths=m[d:]
        assert n==len(paths)
        lights=((1<<d)-1)^heavy
        if any((lights&~P).bit_count()>2 for P in paths):
            skips+=1
            continue
        # If two lights are missing, every other position not on the
        # path survives. All their neighbours there have lost at least two.
        for P in paths:
            if (lights&~P).bit_count()==2:
                u,w=bits(lights&~P)
                f |= (G[u]|G[w]) & heavy & ~P
        extra=False
        for P in paths:
            if not lights&~P:
                continue
            u=next(bits(lights&~P))
            rest=(lights&~P)^(1<<u)
            # Either a second light or a potential nine seeing u.
            for w in bits(rest or (G[u] & ~P & ~f)):
                Tpair=(1<<u)|(1<<w)
                tri=(G[u]>>w)&1
                drop=20+2*(d-8-tri+(not rest))
                tests[drop]+=1
                if drop==18:
                    assert d==8 and tri and rest
                    extra=True
                    continue
                abc=sorted(bits(P),key=lambda j:(G[j]&P).bit_count())
                abc[1],abc[2]=abc[2],abc[1]
                assert [(G[j]&P).bit_count() for j in abc]==[1,2,1]
                K=[8-(lights>>j&1)+(f>>j&1)-(G[j]&Tpair).bit_count() for j in abc]
                assert min(K)>=5 and max(K)<=11
                assert 1524*(26-drop)+score(K)<760*23+312
        ok[d,extra]+=1
    print('Path129 initial rejects',skips,'tests',tests,'upper counts',ok)
    assert tests=={22:5840,20:1835,18:118} and skips==3943
    assert ok=={(9,False):2412,(8,False):200,(8,True):36}
if __name__=='__main__':
    check(Path(sys.argv[1]).read_bytes())
