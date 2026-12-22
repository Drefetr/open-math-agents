"""Check two integer incidence prices excluding order 31, F=22."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions")
L = [(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,3),(4,4)]
N = [(p,j,k) for p,j in [(2,1),(2,2),(3,1),(3,2),(3,3),(4,4)]
     for k in range(j+1)]
prices = [
    (6331115, 9462661, 541160, 0,
     [-1180922,-1252006,-1180922,-1252006,-1323091,-1384021,-1384021,-1457362],
     [30000000,30000000,-827792,-827792,-1323091,-30000000,-30000000,
      -1006650,-1323091,-1323091,-827792,-1052511,-1052511,-1593671,
      -827792,-827792,-1052511,-1593671,-2134831]),
    (7242967, 0, 411246, 1657574,
     [-1392677,-1558435,-1275703,-1425199,-1558435,-1552009,-1604464,-1171580],
     [30000000,30000000,-957826,-911797,-865768,-30000000,-30000000,
      -1404217,-1558435,-1558435,-905371,-792069,-905371,-445735,
      -852916,-552612,-252308,167725,1040967])
]
scale = 10**7


def bits(mask):
    return (i for i in range(13) if (mask >> i) & 1)


def links(path):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    for line in data.splitlines():
        d,*fields = map(int,line.split())
        G = tuple(fields[:d])
        h,_,required,count,*paths = fields[d:]
        assert d in (8,9) and count == len(paths) and not required & ~h
        lights = ((1 << d) - 1) ^ h
        if any((lights & ~p).bit_count() > 9-d for p in paths):
            continue
        for p in paths:
            for y in bits(lights & ~p):
                required |= G[y] & h & ~p
        for values in product((0,1), repeat=(h ^ required).bit_count()):
            f = required + sum(b << i for b,i in zip(values,bits(h ^ required)))
            yield G,h,f


@cache
def weak(G,v):
    m = 511 ^ (1 << v)
    E = [(i,j) for i in bits(m) for j in bits(G[i] & m) if i < j]
    return any(sum(((a >> i) ^ (a >> j)) & 1 for i,j in E) >= len(E)-1
               for a in range(256))


def complete(G,h,f):
    # Nine-centre starts under the hypothesis that all large neighbours are tens.
    w = [((h >> i) & 1) + ((f >> i) & 1) for i in range(9)]
    widths = []
    for v,adj in enumerate(G):
        lost = (511 ^ h) | (1 << v)
        if not (adj & ~h) and not weak(G,v):
            forced = (lost | (adj & ~f)) & ~(1 << v)
            if all((G[i] & ~(1 << v)).bit_count() <= 3
                   and (G[i] & forced).bit_count() <= 1 for i in bits(forced)):
                continue
        while True:
            more = sum(1 << i for i in bits(511 ^ lost)
                       if (G[i] & lost).bit_count() >= w[i])
            if not more:
                break
            lost |= more
        if lost == 511:
            widths.append(7+w[v]-adj.bit_count())
    return tuple(sorted(widths)), sum(a.bit_count() for a in G)//2 - sum(w)


@cache
def feasible(widths,offset):
    p = len(widths)
    if not p:
        return True
    edges = 135-72+offset
    for q in range(22):
        for lost in range((q+1)//2, 3*q+1):
            balance = edges-lost-65
            if balance < 0:
                continue
            hits = sum(widths)-(p-1)*q+min(2*lost,lost+q*q//3)
            if hits < 4*p:
                continue
            g = max(0,(8*(21-q)-2*(edges-lost)+3)//4)
            b = max(i for i in range(22-q)
                    if max(2*i,4*i-i*i//3) <= balance)
            if hits < p*(g-b) or min(widths) < g-b:
                continue
            if (p-5)*g > p*b+2:
                continue
            return True
    return False


def verify(path):
    best = defaultdict(lambda: -10**12)
    counts = defaultdict(int)
    def check(k,d,value):
        counts[k,d] += 1
        best[k,d] = max(best[k,d],value)
        assert value < 0, (k,d,value)
    for G,h,f in links(path):
        d = len(G)
        labels = []
        for i,a in enumerate(G):
            if bool((h >> i) & 1) == (d == 8):
                tag = (a.bit_count(), (a & h).bit_count())
                if d == 8 and (f >> i) & 1:
                    labels.append((0,L.index(tag)))
                else:
                    labels.append((1,N.index(tag+((a & f).bit_count(),))))
        for k,(A,B,C,D,u,v) in enumerate(prices):
            y = A - scale*(d-8) + (1 if d == 8 else -1)*sum((u,v)[a][b] for a,b in labels)
            if d == 9:
                y -= C*f.bit_count()
                if k and y >= 0 and not feasible(*complete(G,h,f)):
                    if not f:
                        continue
                    y -= D
            check(k,d,y)
    for d in range(10,14):
        for l in range(d+1):
            q = d-l
            tags = [z for z,(p,j) in enumerate(L) if j <= q and p-j < l]
            for row in combinations_with_replacement(tags,l):
                a = sum(L[z][0]-L[z][1] for z in row)
                b = sum(L[z][1] for z in row)
                if a%2 or a//2 > l*l//4 or b > (d-4)*q or b < 2*q-q*(q-1):
                    continue
                for k,(A,B,C,D,u,v) in enumerate(prices):
                    if k and d == 13:
                        continue
                    y = A-scale*(d-8)+B*(d-10)+(C+D*(d>=11))*q-sum(u[z] for z in row)
                    check(k,d,y)
    for k,(A,B,C,D,u,v) in enumerate(prices):
        assert min(B,C,D) >= 0 and len(u) == len(L) and len(v) == len(N)
        target = 31*A+3*B-22*scale
        assert target > 0
        print('order 31',k,'target',target,
              [(d,counts[k,d],best[k,d]) for d in range(8,14-k)])


if __name__ == '__main__':
    verify(sys.argv[1])
