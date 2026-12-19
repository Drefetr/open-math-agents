"""Exact order-30 test at 131 edges, using the H36 path and nine-link bounds."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'H36'))
from Drop11 import path_test
from Nine import L, N, bits, complete, links

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

A, B = 7333500, 10**7
D, G, H, J = 2060583, 6985088, 7133819, 62523
U = [5586512, 12410870, -1273841, 5550517, 12374875, 19367053, 19340875, 26474695]
V = [30000000, 30000000, -946849, -8050985, -15464582, -30000000, -30000000,
     -1416885, -8580388, -15565476, -916698, -7800424, -14934243, -22318156,
     -1226627, -8080669, -15184804, -22592402, -30000000]


@cache
def possible(widths,offset):
    p = len(widths)
    if not p:
        return True
    edges = 131-72+offset
    for q in range(21):
        for lost in range((q+1)//2, 3*q+1):
            balance = edges-lost-65
            if balance < 0:
                continue
            hits = sum(widths)-(p-1)*q+min(2*lost,lost+q*q//3)
            if hits < 4*p:
                continue
            g = max(0,(8*(20-q)-2*(edges-lost)+3)//4)
            b = max(i for i in range(21-q)
                    if max(2*i,4*i-i*i//3) <= balance)
            if hits < p*(g-b):
                continue
            return True
    return False

def verify(path):
    best = {}
    counts = Counter()

    def test(d, score):
        best[d] = max(best.get(d, -10**12), score)
        counts[d] += 1
        assert score < 0, (d,score)

    assert min(D,G,H,J) >= 0
    assert len(L) == len(U) and len(N) == len(V)
    assert 30*A - 22*B > 0
    for link, heavy, large in links(path):
        d = len(link)
        score = A - B*(d-8)
        for i, adj in enumerate(link):
            if bool(heavy >> i & 1) == (d == 8):
                tag = adj.bit_count(), (adj & heavy).bit_count()
                if d == 8 and large >> i & 1:
                    score += U[L.index(tag)]
                else:
                    score += (1 if d == 8 else -1)*V[N.index(tag+((adj & large).bit_count(),))]
        for i in bits(large):
            if d == 9:
                score -= H*(link[i] & ~heavy).bit_count() + J*(link[i] & large).bit_count()
            else:
                score -= G*(link[i] & large).bit_count()
        if d == 9 and score >= 0 and not possible(*complete(link, heavy, large)):
            if not large:
                continue
            score -= D
        test(d,score)

    for d in (10,11,12):
        for l in range(d):
            q = d-l
            tags = [i for i,(p,j) in enumerate(L) if j <= q and p-j < l]
            for row in combinations_with_replacement(tags,l):
                a = sum(L[i][0]-L[i][1] for i in row)
                b = sum(L[i][1] for i in row)
                if a%2 or a//2 > l*l//4 or b > (d-4)*q or b < 2*q-q*(q-1):
                    continue
                base = A - B*(d-8) - sum(U[i] for i in row)
                for t in range(q+1):
                    s = q-t
                    if d == 10 and not t and q <= 3 and b > 4*q:
                        continue
                    for c in range(b+1):
                        if c > min(5,l)*s or b-c > min(d-4,l)*t:
                            continue
                        if 2*s > c+s*(q-1) or 2*t > b-c+t*(q-1):
                            continue
                        score = base + D*s*(d>=11) + G*(b-c) + H*c + J*min(t*s,5*s-c)
                        test(d,score)

    print('Order 30 at 131 edges, target', 30*A-22*B, 'counts and maxima',
          [(d,counts[d],best[d]) for d in range(8,13)])


if __name__=='__main__':
    path_test()
    verify(sys.argv[1])
