"""Exact verification of degree-population certificates. No LP library required."""
import csv
import itertools
import sys
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here = Path(__file__).resolve().parent
limits = [14, 13, 12, 10, 4]
# Numerical labels 8-9 = pjk, 8-large = 1000+10p+j, 9-large = 2000
def rows(m, small, large):
    records = {}
    available = [set(), set()]
    for line in open(small):
        M, d, *labels = map(int, line.split())
        if M != m:
            continue
        assert d == len(labels) and d in (8, 9)
        sign = 1 if d == 8 else -1
        near = [0]*3
        c = Counter()
        for label in labels:
            j, x = divmod(label, 1000)
            near[j] += 1
            if j == 2:
                available[d-8].add(x//10)
                c[1000+x//10 if d == 8 else 2000] += 1
            elif j != d-8:
                c[x] += sign
            elif d == 8:
                assert x in (222, 330, 331, 332, 333)
        t = sum(x//100 % 10 for x in labels)
        assert t % 2 == 0
        key = (d, *near, tuple(sorted(c.items())))
        records[key] = max(records.get(key, 0), t//2)
    assert available[0] <= {21,22,30,31,32,33,43,44}
    assert all(x < 50 or x in (54,55) for x in available[1])
    for line in open(large):
        t, d, q, forced, *labels = map(int, line.split())
        assert len(labels) == d-q
        c = Counter()
        for x in labels:
            c[1000+x//10] -= 1
        for k in range(forced, min(q, limits[d-8]-q)+1):
            c[2000] = k-q
            key = (d, d-q, q-k, k, tuple(sorted((a,b) for a,b in c.items() if b)))
            records[key] = max(records.get(key, 0), t)
    return [(*key,t) for key,t in sorted(records.items())]


def applicable(cols, pop):
    a,b,u,v,w = pop
    for i,(d,x,y,k,c,t) in enumerate(cols):
        if not pop[d-8] or x+(d==8)>a or y+(d==9)>b or k+(d>=10)>u+v+w:
            continue
        # Minimum cost of the k large neighbours, reserving this root.
        s = 2*k + max(0,k-u+(d==10)) + max(0,k-u-v+(d in (10,11)))
        if s+y <= limits[d-8]:
            yield i


def baseline(m):
    with open(here.parent/"round3/Survivors.csv") as f:
        return [tuple(map(int,r[2:])) for r in csv.reader(f) if r[0]==str(m)]


def verify(small,large,path):
    survivors = []
    with (here/"Prices.csv").open() as f:
        data = csv.reader(f)
        header=next(data)
        for M in (108,109,110):
            cols = rows(M,small,large)
            reasons = Counter()
            for pop in baseline(M):
                row = next(data)
                assert tuple(map(int,row[:7])) == (M,2*M-200,*pop)
                if row[7]=="price":
                    cert = row[8].split()
                    p = list(map(int,cert[:5]))
                    rate = int(cert[5])
                    charge = dict(tuple(map(int,z.split(":"))) for z in cert[6:])
                    assert rate>=0 and sum(x*y for x,y in zip(p,pop))+3*(M+1)*rate>0
                    for i in applicable(cols,pop):
                        d,x,y,k,c,t = cols[i]
                        assert p[d-8]+t*rate+sum(charge.get(j,0)*f for j,f in c)<=0
                    reasons["price"] += 1
                else:
                    assert row[7]=="keep" and row[8]==""
                    if pop[0]>=13:
                        reasons["sparse"] += 1
                    else:
                        reasons["open"] += 1
                        survivors.append(row[:7])
            print(M,len(baseline(M)),dict(reasons))
        assert next(data,None) is None
    with open(path,"w",newline="") as out:
        w=csv.writer(out,lineterminator="\n")
        w.writerow(header[:7])
        w.writerows(survivors)


if __name__=="__main__":
    verify(*sys.argv[1:])
