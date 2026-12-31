"""Exact two-stage controls. No large-cap hypothesis on the finite examples."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from cut_rewiring import edge, powers
from residual_graph import code
from shared_history import fresh

stats = Counter()


def advance(w, hist, region, links, g, b, k, s):
    q = 1-F(1,2*k)
    mass = lambda a: sum((w[x] for x in a),F(0))
    rem = {x for x in region if w[x]}
    groups = []
    while mass(rem)>len(region):
        hit = next((h&rem for h in hist if 2*k*mass(h&rem)>mass(rem)),None)
        if not hit:
            break
        groups.append(frozenset(hit))
        stats['reuse'] += 1
        rem -= hit
    z = mass(rem)
    if z<=len(region):
        stats['early stop'] += bool(z)
    else:
        assert z*z <= 2*sum(w[x]*w[y] for x,y in product(region,repeat=2)
                            if fresh(x,y,hist))
    while rem:
        for x in sorted(region):
            nb = {y for y in rem if edge(x,y) in links}
            if mass(nb)*s>z:
                groups.append(frozenset(nb))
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
    for prob,keep,history in options:
        vec = tuple(t if x not in region else t/prob if x in keep else F(0)
                    for x,t in enumerate(w))
        out[vec,history] += prob
    assert sum(out.values())==1
    for x,wx in enumerate(w):
        assert sum(p*v[x] for (v,h),p in out.items())==wx
    for x,y in product(range(len(w)),repeat=2):
        cost = sum(p*v[x]*v[y] for (v,h),p in out.items() if fresh(x,y,h))
        assert cost <= w[x]*w[y]*fresh(x,y,hist)/(q if x in region and y in region else 1)
    bill = sum(p*v[x]*v[y] for (v,h),p in out.items()
               for e in links for x,y in [tuple(e)] if fresh(x,y,h))
    assert bill<=z*z/(s*q)
    return z,out


def stage(start, regions, g, b, s):
    n = len(start)
    k = max(sum(x in r for r in regions) for x in range(n))
    q = 1-F(1,2*k)
    law = Counter({(start,()):F(1)})
    for r in regions:
        links = {e for e in g if e<=r and code(g,e,r)<=b}
        new = Counter()
        second = F(0)
        for (w,h),p in law.items():
            z,trans = advance(w,h,r,links,g,b,k,s)
            second += p*z*z
            for state,prob in trans.items():
                new[state] += p*prob
        assert second<=len(r)**2 + 2*q**(-k)*sum(start[x] for x in r)**2
        law = new
    result = Counter()
    for (v,h),p in law.items():
        result[v] += p
        stale = {e for e in g if not fresh(*e,h)}
        assert 2*len(stale)<=b*n*k
        stats['stale positive'] += any(all(v[x] for x in e) for e in stale)
    for e in g:
        x,y = e
        entry = start[x]*start[y]
        bill = sum(p*v[x]*v[y] for (v,h),p in law.items() if fresh(x,y,h))
        assert bill<=entry*q**(-k)
    return result


def compose(g):
    first = list(map(frozenset,[(0,1,2),(1,2,3),(0,1,2)]))
    second = list(map(frozenset,[(0,1,3),(0,1,2,3),(0,2)]))
    mid = stage((F(1),)*5,first,g,1,4)
    assert any(sum(p*w[x]*w[y] for w,p in mid.items())!=1 for x,y in g)
    end = Counter()
    for u,p in mid.items():
        for w,r in stage(u,second,g,0,3).items():
            end[w] += p*r
    assert sum(end.values())==1
    for x in range(5):
        assert sum(p*w[x] for w,p in end.items())==1
    for x,y in g:
        assert sum(p*w[x]*w[y] for w,p in end.items()) <= 3*sum(
            p*w[x]*w[y] for w,p in mid.items())
    stats['terminal weights'] += len(end)


def mixed(g,vertices):
    for subset in powers(g):
        for d,b in [(2,1),(3,2),(2,2)]:
            left = set(subset)
            paid = set()
            losses = 0
            while left:
                star = next((a for x in vertices if 0<len(a:={e for e in left if x in e})<d),None)
                if star:
                    paid.update(star)
                    left -= star
                    continue
                e = next((e for e in left if code(left,e,vertices)<b),None)
                if e is None:
                    break
                losses += 1
                left.remove(e)
            assert len(paid)<d*len(vertices)
            assert all(code(left,e,vertices)>=b for e in left)
            assert all(sum(x in e for e in left)>=d for x in set().union(*left))
            unpaid = subset-paid-left
            assert sum(code(unpaid,e,vertices) for e in unpaid)<=3*losses*(b-1)
            stats['mixed'] += bool(paid and losses)
            stats['survivors'] += bool(left)


if __name__=='__main__':
    compose({edge(x,y) for x,y in [(0,1),(0,2),(1,2),(0,3),(1,3),(3,4)]})
    mixed({edge(x,y) for x,y in combinations(range(6),2) if x//2!=y//2},set(range(6)))
    print(stats)
    assert min(stats.values())>0
