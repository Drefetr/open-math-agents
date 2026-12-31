"""Finite checks of BlockLoads.md, with ambient (frozen) conflicts."""
from itertools import combinations
from collections import Counter
from random import Random
from cut_rewiring import conflicts, edge, powers
from boundary_forests import matching

rng = Random(151)


def check(v, g, layers):
    bad = conflicts(v,g)
    left = set(v)
    for row in layers:
        assert row<=left and not any(q<=row for q in bad)
        # A private blocker per outsider certifies maximal cardinality.
        chosen = set()
        for y in left-row:
            options = [q-{y} for q in bad if y in q and q-{y}<=row]
            if not any(not (b & chosen) for b in options):
                assert len(left)<=10
                assert all(len(t)<=len(row) or any(q<=t for q in bad)
                           for t in powers(left))
                break
            chosen.update(next(b for b in options if not (b&chosen)))
        left -= row
    m = len(layers)
    assert left
    def independent(s):
        return not any(e<=s for e in g)
    beta = min(max(len(i) for i in powers(s) if independent(i))/len(s)
               for s in powers(left) if s)
    options = {(y,j):[q-{y} for q in bad if y in q and q-{y}<=row]
               for y in left for j,row in enumerate(layers)}
    assert all(options.values())
    for s in powers(left):
        if not independent(s):
            continue
        for j in range(m):
            projection = [{rng.choice(sorted(b)) for b in options[y,j]} for y in s]
            assert matching(projection)==len(s)
    count = 0
    for _ in range(12):
        weights = {x:rng.randrange(10) for x in v-left}
        z = {x for x in weights if weights[x]>=5}
        hits = sum(all(b&z for b in row) for row in options.values())
        assert hits*beta<=len(z)+1e-8
        k = (m+1)//2
        batches = [rng.sample(sorted(left),rng.randint(1,min(k,len(left)))) for i in range(7)]
        R = max(Counter(y for s in batches for y in s).values())
        # Independent batches with separate exclusions, fixed before pricing.
        h = m//4
        jobs = []
        for s in batches:
            if not independent(set(s)):
                continue
            excluded = {x for x in v-left if rng.random()<0.15}
            good = {y:[j for j in range(m) if any(not b&excluded for b in options[y,j])]
                    for y in s}
            lost = {y for y in s if len(good[y])<m-h}
            assert len(lost)*(h+1)<=len(excluded)
            jobs.append((set(s)-lost,good))
        for labels,good in jobs:
            used = set()
            for y in labels:
                assert len(good[y])>=k
                used.add(next(j for j in good[y] if j not in used))
        cost = 0
        for s in batches:
            used = set()
            for y in s:
                costs = sorted((min(sum(weights[x] for x in b) for b in options[y,j]),j)
                               for j in range(m))
                cost += costs[k-1][0]
                used.add(next(j for _,j in costs[:k] if j not in used))
            assert len(used)==len(s)
        assert cost*beta*(m-k+1)<=2*R*sum(weights.values())+1e-8
        count += 1
    return count


def lifted():
    # Complete tripartite late block. Add earlier maximum layers backwards.
    v = set(range(4))
    g = {edge(x,y) for x,y in combinations(v,2) if (x,y)!=(2,3)}
    layers = []
    for _ in range(4):
        t = set()
        for y in sorted(v):
            x = len(v)+len(t)
            g.add(edge(x,y))
            t.add(x)
            if y in (2,3):
                t.add(x+1)
                g.update([edge(y,x+1),edge(x,x+1)])
        v |= t
        layers.insert(0,t)
    return check(v,g,layers)


if __name__=='__main__':
    n = lifted()
    # Shared blockers and an ambient triangle whose only tip is removed.
    tri = {edge(i,j) for i,j in combinations(range(3),2)}
    assert n==12
    n += check(set(range(3)),tri,[{0,1}])
    g = tri | {edge(1,3),edge(2,4)}
    assert edge(1,2) not in conflicts(set(range(5)),g)
    assert edge(1,2) in conflicts({1,2},{edge(1,2)})
    n += check(set(range(5)),g,[{0,3,4}])
    for _ in range(50):
        v = set(range(9))
        g = set()
        for i,j in combinations(v,2):
            if rng.random()>0.5:
                continue
            common = {x for x in v if edge(i,x) in g and edge(j,x) in g}
            if not any(e<=common for e in g):
                g.add(edge(i,j))
        left = v.copy()
        layers = []
        bad = conflicts(v,g)
        while True:
            t = max((s for s in powers(left) if not any(q<=s for q in bad)),key=len)
            if t==left:
                break
            layers.append(t)
            left -= t
        if layers:
            n += check(v,g,layers)
    print('weighted and threshold tests',n)
