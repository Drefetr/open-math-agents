"""Second calculation of the width tests. Arguments: staged Parallel and merges.cpp output."""
from itertools import combinations
from pathlib import Path
import sys
from width import DATA, ANCHORS, lower, SMALL

if not __debug__:
    raise RuntimeError('Enable assertions')
par = Path(sys.argv[1])
order = list(map(int,Path(sys.argv[2]).read_text().splitlines()))
assert len(order)==26005 and all(x>=y for x,y in zip(order, lower(26004)))

# Build using the separate 104 input. A clique partition of the candidate
# set gives a bound on the size of a further independent selection.
adj = [set() for _ in range(66)]
code = (par/'104-deficit/sixtysix.txt').read_text().strip()
for i,j in combinations(range(66),2):
    a,b = divmod(j*(j-1)//2+i,6)
    if (ord(code[4+a])-63) & (32>>b):
        adj[i].add(j)
        adj[j].add(i)


def mask(s):
    return sum(1<<i for i in s)


rows = list(map(mask,adj))


def reaches(pool,k):
    if k==0:
        return True
    rest = pool
    order = []
    colour = 0
    while rest:
        colour += 1
        block = rest
        while block:
            v = block & -block
            row = rows[v.bit_length()-1]
            if colour>=k:
                order.append((v,row))
            rest ^= v
            block &= row
    for v,row in reversed(order):
        pool ^= v
        if reaches(pool & ~row,k-1):
            return True
    return False


total = 0
for h in range(1,8):
    ends = set(v for row in DATA[:h] for v in row[:2])
    rest = set(range(66))-ends
    anchors = set(ANCHORS) | {row[0] for row in DATA[h:]}
    assert len(anchors)==13-h and anchors<=rest
    assert all(adj[a].isdisjoint(anchors|ends) for a in anchors)
    for i,(u,v,R,S) in enumerate(DATA[:h]):
        assert adj[u]&ends=={v} and adj[v]&ends=={u}
        for t in (0,1):
            forbid = set((R,S)[t]) | {row[1-t] for row in DATA[h:]}
            assert forbid<=rest-adj[u]-adj[v]
            assert all(adj[a].isdisjoint(forbid) for a in forbid)
            offers = set()
            for j,(x,y,*_) in enumerate(DATA[:h]):
                if i==j:
                    continue
                if (t==0)==(i<j):
                    x,y=y,x
                assert adj[x].isdisjoint(forbid)
                offers.add(y)
            assert not reaches(mask((rest-adj[u]-adj[v]-forbid)|offers),12)
            total += 1
assert total==56
print('Verified',total,'independent trace tests on the 104 file')


def finite(b,h,n):
    p,k = h-1,13-h
    assert n>(2*p-1)*b-(p-1)**2
    def bound(s):
        return SMALL[s] if s<=k+1 else (2*s if s>=2*k-1 else s+s*s//(s-k+1))
    for s in sorted(range(b-p+1), key=bound, reverse=True):
        f = bound(s)
        D = n-f
        if D>2*p*b-p*(p-1):
            continue
        P = 2*(D-p*b)
        if sum(max(0,P+2*p*(s-b+p-1-j)) for j in range(b) if 2*j+k<=s)>b*s:
            continue
        def score(x,y):
            tests = [0]*(x+1)
            for d in range(x+1):
                if 3*d+k<=x:
                    tests[d]=max(0,P-x-y+2*(p-1)*(x-b+p-2-2*d))
                if h*d+k<=x:
                    tests[d]=max(tests[d],D-x-y+2*(p-1)*(x-b-p*d))
            return sum(tests)-x*(b-y)
        for x in range(1,b-p+2):
            for y in range(1,x+1):
                if p*(x+y)>=P:
                    assert score(x,y)>0 or score(y,x)>0
        # Every subsequent D is larger or equal, increasing all charges
        # and only reducing the eligible set of pairs.
        return


for h,a,c,B,start,b0 in [(3,6,1,40,19,40),(4,7,1,46,26,32),(5,17,2,235,125,29),
                         (6,10,1,1855,1822,24),(7,34,3,13002,12844,24)]:
    assert min(order[i]*c-i*a for i in range(B,2*B))>0
    count = 0
    for b in range(start,B):
        n = max(order[b],order[b+13]-(78+h))
        if b<b0 or c*n<=a*b:
            finite(b,h,n)
            count += 1
    print('Width',h,'ordinary tail',B,'shifted from',start,'direct counts',count)
