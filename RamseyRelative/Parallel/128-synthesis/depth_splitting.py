"""Checks for DepthSplitting.md. Run with assertions enabled."""
from itertools import combinations, product
from math import log1p
from cut_rewiring import conflicts, edge, powers, safe
from conditional_copies import test as copied_rank
from conditional_depth import tail


def f(q, a):
    return q+q/(2+log1p(q/a))


def modules(a, sizes):
    # Extra edges pay the prescribed sample size in the initial deletion.
    l = sum(s for s, _ in sizes)
    extra = l-a-1
    assert extra >= 0
    c = a+extra+sum(b for _, b in sizes)
    depths = []
    for take in product((0,1), repeat=len(sizes)):
        hits = sum(x*s for x,(s,b) in zip(take,sizes))
        fresh = extra+sum(s if x else b for x,(s,b) in zip(take,sizes))
        depths.append((hits,c-fresh))
    assert min(t for _,t in depths) == a
    assert depths[-1][0] > depths[-1][1]
    r = min(q for i,t in depths for q in range(1,i+1) if f(q,a)>t)
    return r, {t for i,t in depths if i>=r and f(r,a)>t}


def projections(u, base, pts, bad, a, t, cost):
    e, j = u-base, base-u
    common = u & base
    options = [[(x,y) for x in z & e for y in z & j]
               for z in bad if z <= u | base]
    assert all(options)
    count = 0
    for proj in product(*options):
        for k in (2,3):
            bins = set(range(k))
            for colors in product(range(k), repeat=len(e | pts)):
                label = dict(zip(sorted(e | pts), colors))
                q = [sum(label[x]==i for x in pts) for i in range(k)]
                if max(q)==len(pts):
                    continue
                for z in powers(e):
                    hits = {y:{label[x] for x,v in proj if v==y and x not in z}
                            for y in j}
                    deletions = len(z)+sum(max(0,len(h)-1) for h in hits.values())
                    outputs = [common | {x for x in e-z if label[x]==i} |
                               {y for y,h in hits.items() if i not in (h or {0})}
                               for i in bins]
                    assert all(not any(w <= out for w in bad) for out in outputs)
                    assert sum(map(len,outputs))+deletions==len(u)+(k-1)*len(base)
                    loss = len(z & pts)
                    assert sum(cost(out) for out in outputs)==t+(k-1)*cost(base)+deletions
                    assert deletions+1.5*loss+(k-1)*cost(base)>sum(f(v,a) for v in q)-f(len(pts),a)
                    count += 1
    return count


def graph_test():
    v = set(range(8))
    x = {6,7}
    edges = {edge(i,j) for start in (0,3)
             for i,j in combinations(range(start,start+3),2)}
    bad = conflicts(v,edges)
    assert len(bad)==2
    sets = safe(v,edges)
    c = max(map(len,sets))
    maximal = [s for s in sets if x<=s and not any(s<z for z in sets)]
    cost = lambda s:c-len(s-x)
    a = min(map(cost,maximal))
    assert a==2
    nproj = 0
    samples = list(combinations(v-x,3))
    for sm in samples:
        sample = set(sm)
        rank = copied_rank(v,edges,set(),x,set(),dict.fromkeys(sm,1))
        assert (rank>c)==(sm not in [(0,1,2),(3,4,5)])
        r,u = min(((q,s) for s in maximal for q in range(1,len(sample&s)+1)
                   if f(q,a)>cost(s)),key=lambda z:z[0])
        pts = frozenset(sorted(sample&u)[:r])
        assert f(r-1,a)<=cost(u)<f(r,a)
        assert all(cost(s)>=f(min(r-1,len(pts&s)),a) for s in sets if x<=s)
        if sm not in [(0,1,2), (0,1,3)]:
            continue
        for base in sets:
            if not x<=base or len(u-base)>3:
                continue
            nproj += projections(u,base,pts,bad,a,cost(u),cost)
    assert len(maximal)*tail(6,c-a,3,1)>=1
    return nproj


if __name__=="__main__":
    for a in (1,2,4):
        l = a+5
        assert modules(a,[(2,3)]*l)[0]<=2*a+2
        r, depths = modules(a,[(l,2*l-a-1)])
        assert depths=={l-1} and r>2*(l-1)/3
    r = 10**6
    assert 2*f(r//2,1)-f(r,1)>1
    assert (r//200)*f(200,1)-f(r,1)-(r//200-1)>r/25
    print("Triangle projections and group payments checked:",graph_test())
