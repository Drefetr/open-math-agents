"""Rows for a triangle-free ten-set with one outside vertex peeled."""
from itertools import combinations
from collections import Counter
import sys

def screen(e, a):
    assert len(a) == 12 and sum(x.bit_count() for x in a) == 2*e
    if max(x.bit_count() for x in a) > 7:
        return False
    return all((a[i]&a[j]).bit_count() <= 4 for i,h in enumerate(a)
               for j in range(i) if h>>j&1)

def build():
    count = Counter()
    with open('../order67_exclude45/residual11_exc.txt') as f:
        raw = [int(line.split()[1]) for line in f]
    assert len(raw)==1001
    for t in raw:
        assert 0 <= t < 1<<55
        j = t.bit_count()
        if j > 32:
            continue
        a = [0]*12
        for u in range(11):
            for v in range(u):
                if t>>(u*(u-1)//2+v)&1:
                    a[u] |= 1<<v
                    a[v] |= 1<<u
        if screen(j,a):
            count['padded',j] += 1
            print(j,*a)
    for line in sys.stdin:
        m,*a = map(int,line.split())
        assert 27 <= m <= 34 and len(a)==12 and min(a)>0
        if screen(m,a):
            count['full',m] += 1
            print(m,*a)
    print('Records', sorted(count.items()), file=sys.stderr)

def tripartite(a):
    for i,j,k in combinations(range(12),3):
        z = a[i]&a[j]&a[k]
        if z.bit_count() >= 6 and any((z&a[p]&a[q]&a[r]).bit_count() >= 3
                 for p,q,r in combinations([b for b in range(12) if z>>b&1],3)):
            return True
    return False

def sig(a,mask):
    return tuple(sorted(tuple(sorted((a[j]&mask).bit_count() for j in range(len(a))
                       if a[i]&mask&(1<<j))) for i in range(len(a)) if mask>>i&1))

def check():
    sys.path.insert(0,'../order67_exchange45')
    from link9 import L
    projections = set()
    for g in L:
        if len(g)!=9 or max(map(len,g))>4:
            continue
        a = [sum(1<<j for j in h) for h in g]
        for i,h in enumerate(g):
            for j in h:
                projections.add(sig(a,511^(1<<i)^(1<<j)))
    survivors = []
    excluded = 0
    for line in sys.stdin:
        e,*a = map(int,line.split())
        assert screen(e,a)
        if tripartite(a):
            excluded += 1
            continue
        assert not a[11] and e in (31,32)
        survivors.append((e,a))
    assert excluded==68 and len(survivors)==4
    counts = Counter()
    for e,a in survivors:
        for d in range(2,35-e):
            for p in combinations(range(11),d):
                b = a[:]
                b[11] = sum(1<<i for i in p)
                for i in p:
                    b[i] |= 2048
                counts['attempts'] += 1
                if min(m.bit_count() for m in b)<2 or not screen(e+d,b):
                    continue
                counts['degrees'] += 1
                if any(sig(b,m) not in projections for m in b if m.bit_count()==7):
                    continue
                raise AssertionError((e,b))
    print('Tripartite exclusions',excluded,'Padded survivors',len(survivors))
    print('Reinsertion tests',sorted(counts.items()))

if __name__=='__main__':
    assert sys.argv[1:] in (['--build'],['--check'])
    if sys.argv[1]=='--build':
        build()
    else:
        check()
