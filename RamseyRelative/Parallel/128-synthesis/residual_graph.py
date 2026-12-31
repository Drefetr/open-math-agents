"""Exact local checks. Small graphs test the identities, not the asymptotic cutoff."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from cut_rewiring import edge, powers, conflicts, safe
from shared_history import fresh

stats = Counter()


def code(g, e, region):
    return sum(all(edge(x,z) in g for x in e) for z in region-e)


def update(state, v, edges, g, b, k, s, q):
    w,hist = state
    rem = {x for x in v if w[x]}
    groups = []
    def mass(a):
        return sum((w[x] for x in a), F(0))
    while rem:
        hit = next((h & rem for h in hist if 2*k*mass(h & rem)>mass(rem)),None)
        if not hit:
            break
        groups.append(frozenset(hit))
        stats['reused with edge'] += any(e<=hit for e in g)
        rem -= hit
    z = mass(rem)
    assert z*z <= 2*sum(w[x]*w[y] for x,y in product(v,repeat=2) if fresh(x,y,hist))
    while rem:
        for x in sorted(v):
            nb = {y for y in rem if edge(x,y) in edges}
            if s*mass(nb)>z:
                groups.append(frozenset(nb))
                stats['new with edge'] += any(e<=nb for e in g)
                rem -= nb
                break
        else:
            break
    for h in groups:
        assert all(sum(edge(x,y) in g for y in h-{x})<=b for x in h)
    options = [(q,rem,hist)]
    if groups:
        options.extend(((1-q)/len(groups),h,hist+(h,)) for h in groups)
    else:
        options.append((1-q,set(),hist))
    out = Counter()
    for prob,keep,record in options:
        post = tuple(t if x not in v else t/prob if x in keep else F(0)
                     for x,t in enumerate(w))
        out[post,record] += prob
    assert sum(out.values())==1
    assert all(sum(p*u[x] for (u,h),p in out.items())==t for x,t in enumerate(w))
    for x,y in product(range(len(w)),repeat=2):
        pre = w[x]*w[y]*fresh(x,y,hist)
        post = sum(p*u[x]*u[y] for (u,h),p in out.items() if fresh(x,y,h))
        assert post <= (pre/q if x in v and y in v else pre)
    bill = sum(p*u[x]*u[y] for (u,h),p in out.items()
               for e in edges for x,y in [tuple(e)] if fresh(x,y,h))
    assert bill <= z*z/(q*s)
    return out


def moments(g, n, s):
    family = list(map(frozenset,[(0,1,2),(1,2,3),(0,1,2),(0,1,3,4)]))
    b = 1
    k = max(sum(x in v for v in family) for x in range(n))
    q = 1-F(1,2*k)
    law = Counter({((F(1),)*n,()):F(1)})
    for v in family:
        edges = {e for e in g if e<=v and code(g,e,v)<=b}
        new = Counter()
        for state,p in law.items():
            for st,r in update(state,v,edges,g,b,k,s,q).items():
                new[st] += p*r
        law = new
        for (w,hist),p in law.items():
            stale = {e for e in g if not fresh(*e,hist)}
            assert 2*len(stale)<=b*sum(map(len,hist))<=b*n*k
            cost = sum(prod(w[x] for x in e) for e in stale)
            assert 2*cost <= max(w)**2*b*n*k
            stats['positive stale cost'] += cost>0
            for f in conflicts(set(range(n)),g):
                if len(f)==3:
                    assert prod(w[x] for x in f)<=max(w)**3
    stats['outcomes'] += len(law)


def residual(g, vertices):
    cap = max(map(len,safe(vertices,g)))
    sets = [v for v in powers(vertices) if len(v)<=cap]
    b = 1
    def counted(h,v):
        return {e for e in h if e<=v and code(g,e,v)<=b}
    h = g.copy()
    for v in sorted(sets,key=lambda v:(v=={0,1,2,3},len(v)),reverse=True):
        if 2*len(counted(h,v))>len(v):
            h -= counted(h,v)
    assert all(2*len(counted(h,v))<=len(v) for v in sets)
    stats['frozen differences'] += sum(code(h,e,v)!=code(g,e,v)
                                       for v in sets for e in h if e<=v)
    adj = lambda x:{y for y in vertices if edge(x,y) in g}
    assert sum(code(g,e,vertices) for e in h)==sum(
        sum(e<=adj(x) for e in h) for x in vertices)
    for w in powers(vertices):
        r = {e for e in g if e<=w}
        for deleted in powers(r):
            left = r-deleted
            initial = left.copy()
            loss = 0
            while True:
                e = next((e for e in left if code(left,e,w)<2),None)
                if e is None:
                    break
                loss += code(left,e,w)
                left.remove(e)
            triangles = lambda a:sum(code(a,e,w) for e in a)//3
            assert triangles(initial)-triangles(left)==loss
            stats['peelings'] += 1


if __name__ == '__main__':
    graph = {edge(*p) for p in [(0,1),(1,2),(0,2),(0,3),(1,3),(0,4),(2,5)]}
    for s in [1,2,4]:
        moments(graph,6,s)
    residual(graph,set(range(6)))
    residual({e for e in graph if max(e)<4},set(range(6)))
    residual({edge(x,y) for x,y in combinations(range(6),2) if x//2!=y//2},set(range(6)))
    print(stats)
    assert min(stats.values())>0
