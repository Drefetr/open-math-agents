"""Exact verification of degree-population certificates. No LP library required."""
import csv
import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here = Path(__file__).resolve().parent
limits = [15, 15, 13, 12, 4]
# Numerical labels 8-9 = pjk, 8-large = 1000+10p+j, 9-large = 2000
def rows(m, small, large):
    records = {}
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
                c[1000+x//10 if d == 8 else 2000] += 1
            elif j != d-8:
                c[x] += sign
            elif d == 8:
                # Twice the number of light edges plus twelve per light triangle.
                c[3000] += 1 + 2*(x//100 - x//10%10)
                if m < 116:
                    assert x//10 in (22,33)
        if d==8 and m<116:
            assert near[0]<=3
            assert all(z//100==3 or near[0]==1 for z in labels if z<1000)
            assert sum(z//100%10 for z in labels)<=24
        t = sum(x//100 % 10 for x in labels)
        assert t % 2 == 0
        key = (d, *near, tuple(sorted(c.items())))
        records[key] = max(records.get(key, 0), t//2)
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
        r = max(0,k-u+(d==10))
        z = max(0,k-u-v+(d in (10,11)))
        cost = y+2*k+r+z
        if (cost>limits[d-8] or (d==9 and cost==15 and r)
            or (d==10 and cost==13 and r and k+r+z>3) or (d==11 and cost+r+z>12)):
            continue
        yield i


def baseline(m):
    return [(a,b,c,d,e) for e in range(7) for d in range(9) for c in range(13)
            if (b:=2*m-208-2*c-3*d-4*e)>=0 and (a:=26-b-c-d-e)>=0]


def file_for(m):
    return "large"+str(2*(m//2))


PAIR = {
    (113,9,16,1,0,0), (113,10,15,0,1,0), (113,10,14,2,0,0),
    (113,11,12,3,0,0), (114,9,16,0,0,1)
}


def verify(work):
    # Using an even layer for its successor must cover every raw offer.
    offers = {(m,d):set() for m in range(112,117) for d in (8,9)}
    for line in (work/'small').open():
        m,d,*r=map(int,line.split())
        offers[m,d].update(x%1000//10 for x in r if x>=2000)
    for (m,d),pairs in offers.items():
        assert pairs <= offers[2*(m//2),d]
    with (here/'Populations.csv').open() as f:
        data = csv.reader(f)
        assert next(data) == "M E_Q n8 n9 n10 n11 n12 status cert".split()
        for m in range(112,117):
            small = work/('pairsmall' if 113<=m<=115 else 'small')
            large = work/file_for(m)
            cols = rows(m, small, large)
            assert len(cols)==[5059,4738,20337,20337,78972][m-112]
            reasons = Counter()
            cache = {}
            for pop in baseline(m):
                row = next(data)
                assert len(row)==9 and tuple(map(int,row[:7]))==(m,2*m-208,*pop)
                mode, cert = row[7:]
                reasons[mode]+=1
                if mode=="price":
                    words = cert.split()
                    p = list(map(int,words[:5]))
                    rate = int(words[5])
                    costs = dict(tuple(map(int,z.split(":"))) for z in words[6:])
                    bonus = costs.get(3000,0)
                    assert min(rate,bonus)>=0
                    assert (sum(a*b for a,b in zip(p,pop))+3*(m+1)*rate
                            +2*(24-m+8*pop[0])*bonus > 0)
                    # Reusing a price is valid only after retesting availability.
                    if cert not in cache:
                        cache[cert] = [r for r in cols
                            if p[r[0]-8]+rate*r[5]+sum(costs.get(j,0)*f for j,f in r[4])>0]
                    assert next(applicable(cache[cert],pop),None) is None
                elif mode=="pair":
                    assert (m,*pop) in PAIR and cert=="Pair.py"
                elif mode=="sparse":
                    assert m==115 and pop[0]>=14 and cert=="Sparse.md"
                else:
                    assert mode=="open" and cert=="" and m>=114
            print(m,len(baseline(m)),dict(reasons),len(cache),"distinct price vectors")
        assert next(data,None) is None


if __name__=="__main__":
    verify(Path(sys.argv[1]))
