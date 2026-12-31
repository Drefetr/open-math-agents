"""Exact checks for the conditional weight process, including last shared updates."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from cut_rewiring import conflicts, edge, powers, safe

stats = Counter()


def bucket(w):
    assert w >= 1
    h = (w.numerator-1).bit_length() - (w.denominator-1).bit_length()
    while 2**h < w:
        h += 1
    while h and 2**(h-1) >= w:
        h -= 1
    return h


def step(w, users, g, cap, s):
    groups = defaultdict(set)
    for x in users:
        if w[x]:
            groups[bucket(w[x])].add(x)
    stats['mixed'] += len(groups) > 1
    out = Counter()
    zero = tuple(F(0) if x in users else v for x,v in enumerate(w))
    out[zero] = F(1)
    for h,live in groups.items():
        p = F(1,(h+1)*(h+2))
        classes = []
        while live:
            for x in sorted(live):
                nb = {y for y in live if edge(x,y) in g}
                if sum(w[y] for y in nb) > p*cap/s:
                    assert not any(e <= nb for e in g)
                    classes.append(nb)
                    live -= nb
                    break
            else:
                break
        assert len(classes) <= s*2**h/p
        stats['peeled'] += len(classes)
        stats['live edge'] += any(e <= live for e in g)
        options = [(live,p/2)] + [(a,p/(2*len(classes))) for a in classes]
        for keep,prob in options:
            v = tuple(w[x]/prob if x in keep else z for x,z in enumerate(zero))
            assert all(v[x] <= 4*s*(h+2)**4*w[x]**2 for x in keep)
            out[v] += prob
            out[zero] -= prob
    assert min(out.values()) >= 0 and sum(out.values()) == 1
    for x,a in enumerate(w):
        assert sum(p*v[x] for v,p in out.items()) == a
    bill = F(0)
    for e in g:
        x,y = e
        cost = sum(p*v[x]*v[y] for v,p in out.items())
        if e <= users:
            bill += cost
        else:
            assert cost == w[x]*w[y]
    assert bill <= F(cap,s)*sum(w[x] for x in users)
    return out


def audit(either, s):
    vertices = set(range(6))
    g = {edge(*pair) for pair in [(0,1),(1,2),(2,0),(0,3),(1,3),(0,4),(2,5)]}
    family = list(map(set, [(0,1,5),(0,1),(1,2,3),(0,2,3),(0,1,5)]))
    nominations = list(map(set, [(0,1,5),(0,1),(1,3),(0,2),(0,1)]))
    choices = safe(vertices,g)
    assert all(a in choices and u <= a for a,u in zip(family,nominations))
    cap = max(map(len,choices))
    bare = {e for e in conflicts(vertices,g) if len(e)==2}
    last = {e:max(i for i,u in enumerate(nominations) if e <= u)
            for e in g if any(e <= u for u in nominations)}
    assert last[edge(0,1)] == 4
    one = {e for e in g if any(e <= a and e & u for a,u in zip(family,nominations))}
    assert one-last.keys()
    law = Counter()
    if either:
        p = F(1,2*len(family))
        for marked in powers(set(range(len(family)))):
            v = []
            for x in vertices:
                want = {i for i,u in enumerate(nominations) if x in u}
                all_ids = {i for i,a in enumerate(family) if x in a}
                event = p**len(want)*(1-p)**len(all_ids-want)
                v.append(1/event if marked&all_ids == want else F(0))
            law[tuple(v)] += p**len(marked)*(1-p)**(len(family)-len(marked))
    else:
        law[(F(1),)*len(vertices)] = F(1)
    fixed = {}
    for i in range(-1,len(family)):
        if i >= 0:
            new = Counter()
            for w,p in law.items():
                for v,q in step(w,nominations[i],g,cap,s).items():
                    if q:
                        new[v] += p*q
            law = new
        assert sum(law.values()) == 1
        assert all(sum(p*w[x] for w,p in law.items()) == 1 for x in vertices)
        cost = {e:sum(p*w[x]*w[y] for w,p in law.items()) for e in g for x,y in [tuple(e)]}
        assert all(cost[e]==1 for e in bare)
        if either:
            assert all(cost[e]==0 for e in one-last.keys())
        assert all(cost[e]==v for e,v in fixed.items())
        paid = {e:cost[e] for e in last if last[e] == i}
        if i >= 0:
            assert sum(paid.values()) <= F(cap,s)*len(nominations[i])
        fixed.update(paid)
    assert sum(fixed.values()) <= F(cap,s)*sum(map(len,nominations))
    stats['final states'] += len(law)


if __name__ == '__main__':
    for either,s in product([False,True],[1,3,7]):
        audit(either,s)
    for w in product(map(F,[0,1,F(3,2),2,5]),repeat=3):
        step(w,{0,1,2},{edge(0,1),edge(1,2)},4,1)
    assert all(stats[key] for key in ['mixed','peeled','live edge','final states'])
    print(stats)
