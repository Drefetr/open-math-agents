"""Exact local moment tests. Small controls need not satisfy the asymptotic M <= C."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from cut_rewiring import conflicts, edge, safe

stats = Counter()


def fresh(x,y,hist):
    return not any(x in group and y in group for group in hist)


def step(state, a, v, g, k, s, q):
    w,hist = state
    rem = {x for x in a if w[x]}
    classes = []
    def mass(points):
        return sum((w[x] for x in points), F(0))
    while rem:
        hit = next((rem & group for group in hist
                    if 2*k*mass(rem & group) > mass(rem)), None)
        if not hit:
            break
        classes.append(frozenset(hit))
        stats['old class'] += 1
        rem -= hit
    z = mass(rem)
    y_mass = mass(rem | (v-a))
    assert z*y_mass <= 2*sum(w[x]*w[y] for x in rem for y in rem | (v-a)
                             if fresh(x,y,hist))
    while rem:
        for x in sorted(v):
            nb = {y for y in rem if edge(x,y) in g}
            if s*mass(nb) > z:
                classes.append(frozenset(nb))
                stats['new class'] += 1
                stats['passive pivot'] += x not in a
                rem -= nb
                break
        else:
            break
    assert all(not any(e<=group for e in g) for group in classes)
    options = [(q, rem | (v-a), hist)]
    if classes:
        options.extend(((1-q)/len(classes),group,hist+(group,)) for group in classes)
    else:
        options.append((1-q,set(),hist))
    out = Counter()
    for prob,keep,record in options:
        post = tuple(value if x not in v else value/prob if x in keep else F(0)
                     for x,value in enumerate(w))
        out[post,record] += prob
    assert sum(out.values()) == 1
    for x,t in enumerate(w):
        assert sum(prob*u[x] for (u,h),prob in out.items()) == t
    for x,y in product(range(len(w)),repeat=2):
        pre = w[x]*w[y]*fresh(x,y,hist)
        post = sum(prob*u[x]*u[y] for (u,h),prob in out.items() if fresh(x,y,h))
        assert post <= (pre/q if x in v and y in v else pre)
    bill = sum(prob*u[x]*u[y] for (u,h),prob in out.items()
               for e in g if e <= v and e & a for x,y in [tuple(e)])
    stats['positive bill'] += bool(bill)
    assert bill <= z*y_mass/(s*q)
    return out


def audit(either,s):
    vertices = set(range(6))
    g = {edge(*pair) for pair in [(0,1),(1,2),(2,0),(0,3),(1,3),(0,4),(2,5)]}
    family = list(map(set, [(0,1,5),(0,1),(1,2,3),(0,2,3),(0,1,5)]))
    active = list(map(set, [(0,1,5),(0,1),(1,3),(0,2),(5,)]))
    lists = family if either else active
    choices = safe(vertices,g)
    assert all(v in choices and a <= v for v,a in zip(lists,active))
    k = max(sum(x in a for a in active) for x in vertices)
    d = max(sum(x in v for v in lists) for x in vertices)
    q = 1-F(1,2*d)
    last = {e:max(i for i,(a,v) in enumerate(zip(active,lists)) if e<=v and e&a)
            for e in g if any(e<=v and e&a for a,v in zip(active,lists))}
    bad = conflicts(vertices,g)
    law = Counter({((F(1),)*len(vertices),()):F(1)})
    fixed = {}
    for i,(a,v) in enumerate(zip(active,lists)):
        new = Counter()
        for state,p in law.items():
            for st,r in step(state,a,v,g,k,s,q).items():
                new[st] += p*r
        law = new
        assert sum(law.values()) == 1
        def moment(e):
            return sum(p*prod(w[x] for x in e) for (w,h),p in law.items())
        for e in bad:
            if len(e)==2:
                assert moment(e)==1
            else:
                assert moment(e)<=q**(-3*d)
        for e,cost in fixed.items():
            if e<=v:
                assert not e&a
                assert moment(e)==cost/q
                stats['later passive'] += cost>0
            else:
                assert moment(e)==cost
        fixed = {e:moment(e) for e,j in last.items() if j<=i}
        for x,y in product(vertices,repeat=2):
            assert sum(p*w[x]*w[y] for (w,h),p in law.items()
                       if fresh(x,y,h)) <= q**(-d)
    stats['terminal states'] += len(law)


if __name__ == '__main__':
    for either,s in product([False,True],[1,2,4,10]):
        audit(either,s)
    assert min(stats.values())>0
    print(stats)
