"""Regression checks for StrictRequests.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts, safe, powers
from boundary_forests import matching


def audit(v,g,indices):
    assert not any(all(edge(i,j) in g for i,j in combinations(f,2))
                   for f in combinations(v,4))
    good = set(safe(v,g))
    c = max(map(len,good))
    tops = sorted((t for t in good if len(t)==c),key=lambda t:sorted(t))
    ts = [tops[i] for i in indices]
    bad = conflicts(v,g)
    block = [{x:[f-{x} for f in bad if x in f and f-{x}<=t] for x in v-t}
             for t in ts]
    pool = set(v)
    double = False
    for t in ts:
        pool -= t
        for y in t:
            entrants = {x for x in v-t if (t-{y})|{x} in good}
            assert len(entrants)<=2
            if len(entrants)==2:
                double = True
                assert sum(edge(y,z) in g for z in t-{y})>=2
            pool -= entrants
    ds = [set() for _ in ts]
    chosen = []
    for x in sorted(pool):
        if any(edge(x,y) in g for y in chosen):
            continue
        fresh = [next((f for f in b[x] if not f&d),None) for b,d in zip(block,ds)]
        if None in fresh:
            continue
        chosen.append(x)
        for b,d,f in zip(block,ds,fresh):
            pair = next((q for q in b[x] if not q&f),None)
            if pair:
                points = f|pair
            else:
                points = next(a|z for a,z in combinations(b[x],2) if not a&z)
            assert f<=points and len(points)<=4
            d.update(points)
    assert len(pool)<=(2*len(ts)+1)*len(chosen)*(c-1)
    for t,b in zip(ts,block):
        for subset in powers(chosen):
            if subset:
                cost = min(len(r) for r in powers(t) if (t-r)|subset in good)
                assert cost>len(subset)
        records = [(x,f) for x in chosen for f in b[x]]
        for p in product(*(f for _,f in records)):
            rows = [{z for (a,_),z in zip(records,p) if a==x} for x in chosen]
            for y in t:
                assert matching([r-{y} for r in rows])==len(chosen)
    return double,len(pool),len(chosen),c


def module(k):
    return {edge(k,k+1),edge(k+2,k+3)}|{
        edge(k+i,k+j) for i in range(4) for j in (4,5)}


if __name__=="__main__":
    double = {edge(i,j) for f in [(0,4,5),(1,4,5),(0,2,4),(0,3,5)]
              for i,j in combinations(f,2)}
    assert audit(set(range(6)),double,[0])[0]
    # Two different prescribed maxima, each module supplies two candidates.
    simultaneous = audit(set(range(14)),module(0)|module(6)|{edge(12,13)},[0,1])
    assert simultaneous[1:]==(4,2,9)
    # A positive order lower bound with one prescribed maximum.
    ring = {edge(i,(i+d)%13) for i in range(13) for d in (1,5)}
    one = audit(set(range(13)),ring,[0])
    assert one[-1]==4 and one[2]>0
    print("double entrant passed, simultaneous",simultaneous,"ring",one)
