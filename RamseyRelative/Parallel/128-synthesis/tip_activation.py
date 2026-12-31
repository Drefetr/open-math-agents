"""Finite tests of correlated tip activation. No Ramsey asymptotics assumed."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from math import prod
from cut_rewiring import edge, powers, conflicts


def audit(g, base, initial, xset, req, low, high, p, stats):
    adj = lambda x: {v for v in base | initial if edge(x,v) in g}
    pal = {x:adj(x)&base for x in initial}
    load = lambda t,r: sum({t,r} <= pal[x] for x in initial)
    k = max(map(len, req.values()))
    assert all(req[x] <= pal[x] for x in xset)
    assert all(not low <= load(t,r) < high for x in xset
               for t,r in combinations(req[x],2))
    veto = {x:(pal[x]-req[x]) | {r for r in base-pal[x]
            if any(load(t,r) >= high for t in req[x])} for x in xset}
    bad = [b for b in conflicts(base|initial,g) if b <= xset]
    d = max(len(pal[x]) for x in initial)
    delta = max(len(adj(t)) for t in base|initial)
    assert all(len(veto[x]) <= d + F(k*delta*d,high) for x in xset)
    assert all(pal[x]&pal[y] for b in bad if len(b)==3 for x,y in combinations(b,2))
    prob = {x:p**len(req[x])*(1-p)**len(veto[x]) for x in xset}
    lam = min(prob.values())/2
    u = (1-p)**(-max(map(len,veto.values())))
    mass = Counter()
    light = set()
    for active in powers(base):
        wt = p**len(active)*(1-p)**len(base-active)
        live = {x for x in xset if req[x]<=active and not veto[x]&active}
        for x in live:
            mass[x] += wt*lam/prob[x]
        for b in bad:
            if not b <= live:
                continue
            mass[b] += wt*prod(lam/prob[x] for x in b)
            if len(b)==2:
                stats['bare'] += 1
                continue
            if any(all(not req[x]&pal[y] for y in b-{x}) for x in b):
                stats['residual'] += 1
                continue
            light.add(b)
            stats['light'] += 1
            assert any(load(t,r)<low for x,y,z in permutations3(b)
                       for t in active&pal[x]&pal[y] for r in active&pal[x]&pal[z])
    assert all(mass[x]==lam for x in xset)
    assert len(light) <= len(xset)*d**3*delta*low
    for b in bad:
        inflation = 1 if len(b)==2 else p**(-(3*k//2))
        assert mass[b] <= (lam*u)**len(b)*inflation
        stats['excluded'] += (mass[b]==0)
        stats['inflated'] += (mass[b]>lam**len(b))


def permutations3(b):
    for x in b:
        y,z = b-{x}
        yield x,y,z


def paths(ground, start, load, threshold, steps):
    reached = {start}
    for _ in range(steps):
        reached |= {v for v in ground-reached
                    if any(load[edge(v,t)] >= threshold for t in reached)}
    return reached


def component_checks():
    # Every ordering, including ties, of three thresholds on four tips.
    tips = set(range(4))
    pairs = list(map(frozenset, combinations(tips,2)))
    bypass = 0
    for values in product(range(1,4), repeat=len(pairs)):
        h = dict(zip(pairs,values))
        bad = 0
        for low in (1,2,3):
            hi = {t:paths(tips,t,h,low+1,4) for t in tips}
            lo = {t:paths(tips,t,h,low,4) for t in tips}
            if hi != lo:
                bad += 1
                continue
            for t,r in combinations(tips,2):
                if h[edge(t,r)] >= low:
                    assert r in hi[t]
                    bypass += h[edge(t,r)] == low
        assert bad <= len(tips)-1
    assert bypass
    print('Indirect heavy paths checked', bypass)


def check():
    component_checks()
    # Three independent classes. Each pair of classes shares a separate tip.
    # Freeze the pair loads before restricting the first two classes.
    base = set('abc')
    initial = set(range(8))
    classes = [{0,3,4},{1,5},{2}]
    g = {edge(6,7)}
    for i,j in combinations(range(3),2):
        g.update(edge(x,y) for x in classes[i] for y in classes[j])
        g.update(edge(x,'abc'[3-i-j]) for x in classes[i]|classes[j])
    xset = {0,1,2,6,7}
    stats = Counter()
    for a,b,c in product(powers(set('bc')),powers(set('ac')),powers(set('ab'))):
        req = {0:a,1:b,2:c,6:set(),7:set()}
        for low,high in [(1,2),(2,3),(3,4),(4,5)]:
            if any(len(group)==low and len(req[i])==2 for i,group in enumerate(classes)):
                continue
            for p in [F(1,5),F(1,2)]:
                audit(g,base,initial,xset,req,low,high,p,stats)
    assert all(stats[key] for key in ['bare','residual','light','excluded','inflated'])
    print(stats)


if __name__ == '__main__':
    check()
