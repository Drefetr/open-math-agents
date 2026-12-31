"""Check ReturnBudget.md with physical rank resilience in place of Ramsey tables."""
from fractions import Fraction as F
from math import ceil
from random import Random
from cut_rewiring import powers, conflicts, rank, edge
from selection_layers import pack
from tip_charges import closure


def records(bad, pool, w, edges):
    out = {}
    for clique in bad:
        if not clique & pool or not clique-pool <= w:
            continue
        record = clique-pool
        tips = frozenset(z for z in w-record if all(edge(z,x) in edges for x in record))
        if len(record) == 1 or tips:
            owners = out.get(record,(frozenset(),None))[0] | (clique & pool)
            out[record] = (owners,tips if len(record)>1 else frozenset())
    return out


def supported(pool, data, t):
    rows = {i:[] for i in pool}
    for e,(labels,tips) in data.items():
        if e <= t:
            assert not tips & t
            for i in labels & pool:
                rows[i].extend([e | {z} for z in tips] if tips else [e])
    return pack(list(rows.values()))


def moves(data):
    points = set().union(*data)
    for x in points:
        yield F(sum(x in e for e in data)),frozenset([x])
    tips = set().union(*(z for _,z in data.values()))
    for y in powers(tips)[1:]:
        yield F(sum(bool(z) and z <= y for _,z in data.values()), len(y)),y


def check(p, h, edges, expected=None):
    bad = conflicts(h | p,edges)
    cap = rank(h | p,edges)
    assert not any(e <= p for e in edges)
    info,choices = {},{}
    for d in powers(h):
        w = h-d
        data = records(bad,p,w,edges)
        current = conflicts(w,{e for e in edges if e <= w})
        safe = [t for t in powers(w) if not any(e <= t for e in current)]
        assert bool(data) == any(any(e <= p | t for e in bad) for t in safe)
        info[d] = data
        choices[d] = safe
    empty = frozenset()
    c = min(len(d) for d,r in info.items() if not r)
    n = len(info[empty])
    limits, rates = [],[]
    for depth in range(1,len(p)+1):
        length = cap-depth+1
        m = len(p)-depth+1
        limit = min(len(d) for d,s in choices.items() if max(map(len,s)) < length)-1
        limits.append(limit)
        if limit < 0:
            rates.append(F(1))
            continue
        k = min(m,max(supported(p,info[empty],t) for t in choices[empty] if len(t)==length))
        rates.append(min(max(F(i),F(ceil(F(m,i)),k)) for i in (1,2,3)))
    q = limits[-1]+1
    assert 0 <= q <= c
    profile = [max(r for b,r in zip(limits,rates) if b >= j) for j in range(q)]
    if expected is not None:
        assert profile == expected,profile
    assert n-c >= sum(u-1 for u in profile)
    assert sum(profile) == sum((b-prev)*max(rates[i:])
        for i,(b,prev) in enumerate(zip(limits,[-1]+limits)))
    d = empty
    while len(d)<q and profile[len(d)]>1:
        price,y = max(moves(info[d]),key=lambda x:x[0])
        assert price >= profile[len(d)]
        assert len(info[d])-len(info[d|y]) >= price*len(y)
        d |= y
    for i,b in enumerate(limits):
        if b < 0:
            continue
        rho = 1+F(n-q,b+1)
        d = empty
        while True:
            data = info[d]
            degree = {x:sum(x in e for e in data) for x in h-d}
            if max(degree.values(),default=0)>rho:
                y = {max(degree,key=degree.get)}
            else:
                y = closure({e:z for e,(_,z) in data.items() if z},rho)
            if not y:
                break
            assert len(data)-len(info[d|y]) > rho*len(y)
            d |= y
        assert len(d) <= b
        assert all(u <= rho for u,_ in moves(data))
        for t in choices[d]:
            if len(t)<cap-i:
                continue
            for a in powers(p)[1:]:
                m = len(a)+len(t)-cap
                if m>0:
                    bound = ceil(ceil(F(m,min(3,int(rho))))/rho)
                    assert supported(a,data,t)>=bound,(a,data,t,bound,cap,rho,d,p,edges)
    return bool(profile and profile[0]>1)


def private(p,k):
    labels, tips = set(range(p)),set(range(10,10+k))
    h, edges = set(tips),set()
    for z in tips:
        h.add(z+10)
        edges.add(edge(z,z+10))
    for i in labels:
        x,y = (i,0),(i,1)
        h.update([x,y])
        edges.add(edge(x,y))
        edges.update(edge(v,w) for v in (x,y) for w in tips | {i})
    t = h-tips
    assert rank(h|labels,edges)==len(t)
    assert supported(labels,records(conflicts(h|labels,edges),labels,h,edges),t)==k
    return check(labels,h,edges,[F(2),F(3,2)] if (p,k)==(4,2) else None)


if __name__ == '__main__':
    hits = [private(3,k) for k in (1,2)] + [private(4,2)]
    # One record keeps both owners, also under restriction to a subpool.
    shared = records({edge(0,2),edge(1,2)},{0,1},{2},set())
    assert all(supported({i},shared,{2})==1 for i in (0,1))
    # The middle point of this path is an endpoint collision.
    p,h = set('ab'),set('1234zw')
    g = {edge(i,j) for i,j in ('12','23','34','b2','b3','zw')}
    g.update(edge(i,j) for i in 'az' for j in '1234')
    hits.append(check(p,h,g))
    rng = Random(151)
    for _ in range(40):
        pool,h = set(range(3)),set(range(3,9))
        edges = {edge(x,y) for x in (3,4,5) for y in (6,7,8) if rng.random()<.45}
        edges.update(edge(x,y) for x in pool for y in h if rng.random()<.5)
        hits.append(check(pool,h,edges))
    assert sum(hits)>0
    print(len(hits),'host tests,',sum(hits),'with a positive cumulative surcharge')
