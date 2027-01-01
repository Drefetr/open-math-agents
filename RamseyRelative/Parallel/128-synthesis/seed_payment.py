"""Finite checks of marginal payment. Standard library only."""
from functools import lru_cache
from itertools import combinations
from random import Random


def subsets(v):
    return [frozenset(a) for j in range(len(v)+1) for a in combinations(v,j)]


def conflicts(v,edges):
    edges = {e for e in edges if e<=v}
    adj = {x:set() for x in v}
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    tri = set()
    for x,y in edges:
        common = adj[x]&adj[y]
        assert not any(adj[z]&common for z in common)
        tri.update(frozenset((x,y,z)) for z in common)
    return tri | {e for e in edges if not any(e<=w for w in tri)}


def support(r,y,f):
    obligations = {w&r for w in f if w<=r|y}
    forced = frozenset().union(*(a for a in obligations if len(a)==1))
    pairs = [a for a in obligations if not a&forced]
    b = next(a for a in subsets(r-forced) if all(a&e for e in pairs))
    i = r-forced-b
    mate = {}
    def path(u,visited):
        for z in i-visited:
            if {u,z} not in pairs:
                continue
            visited.add(z)
            if z not in mate or path(mate[z],visited):
                mate[z] = u
                return True
        return False
    for u in b:
        path(u,set())
    return forced|b|frozenset(mate)


def trial(v,edges):
    f = conflicts(v,edges)
    ok = [s for s in subsets(v) if all(not w<=s for w in f)]
    c = max(map(len,ok))
    r = min((s for s in ok if len(s)==c),key=sorted)
    yy = [s for s in ok if not s&r]
    p = {y:min(len(d) for d in subsets(r) if (r-d)|y in ok) for y in yy}
    ext = {y:max(len(s-y) for s in ok if y<=s) for y in yy}
    score = {y:p[y]+ext[y]-c for y in yy}
    totals = [0,0,0]
    for y in yy:
        j = support(r,y,f)
        assert len(j)<=2*p[y]
        assert all(len(d&j)>=p[y] for d in subsets(r) if (r-d)|y in ok)
        totals[0] += 1
        if not y or any(score[z]>score[y] for z in yy if y<=z):
            continue
        strict = all(score[z]<score[y] for z in yy if y<z)
        for s in ok:
            if y<=s:
                for z in subsets(s-y-r):
                    assert ext[y]-len(s-y)>=p[y|z]-p[y]-len(z)+int(strict and bool(z))
        for k in subsets(v-y):
            if any(w&y and not w&k for w in f):
                continue
            u = v-y-k
            if not u:
                continue
            fresh = conflicts(u,edges)
            free = set(r-j)
            bonus = {}
            for x in sorted(u-r):
                blocks = [e-{x} for e in f if x in e and e-{x}<=free]
                take = 0
                for a in blocks:
                    if a<=free:
                        free -= a
                        take += 1
                if take:
                    bonus[x] = take-1
            if strict and bonus:
                bonus[min(bonus)] += 1
            best = max(len(s)+sum(bonus.get(x,0) for x in s) for s in subsets(u)
                       if all(not e<=s for e in fresh))
            assert best<=ext[y]
            totals[1] += 1
            totals[2] += int(any(bonus.values()))
    return totals


def control(t):
    edges = set()
    def add(a,b):
        edges.add(frozenset((a,b)))
    k = {'y'}
    ref,other = set(),{'y'}
    for i in range(t):
        add('y',('r',i))
        ref.add(('r',i))
        k.add(('r',i))
        if i:
            add(('r',i),('d',i))
            other.add(('d',i))
    labels = set()
    for m in range(2):
        for i in range(t):
            ports = []
            for name in 'xz':
                x = (m,name)
                labels.add(x)
                a,bp,b,ap = [(m,i,name,u) for u in range(4)]
                for u,v in zip([x,a,bp,b,ap],[a,bp,b,ap,x]):
                    add(u,v)
                ref.update([a,b])
                other.update([bp,ap])
                ports.append([a,ap])
            if i:
                c,w = (m,i,'c'),(m,i,'w')
                for a in ports[0]:
                    for b in ports[1]:
                        add(a,b)
                for a in sum(ports,[]):
                    add(a,c)
                    add(a,w)
                add('y',c)
                k.add(c)
                cycle = [w]+[(m,i,u) for u in range(4)]
                for a,b in zip(cycle,cycle[1:]+[w]):
                    add(a,b)
                ref.update(cycle[1::2])
                other.update(cycle[2::2])
    for u in 'xz':
        for w in 'xz':
            add((0,u),(1,w))
    vertices = frozenset().union(*edges)
    cap = 13*t-4
    assert len(ref)==len(other)==cap and not ref&other and len(k)==3*t-1
    f0 = conflicts(vertices,edges)
    assert all(not e<=ref and not e<=other for e in f0)
    for z in subsets(labels):
        ins = z|{'y'}
        if any(e<=ins for e in f0):
            continue
        forced = {next(iter(e&ref)) for e in f0 if e<=ref|ins and len(e&ref)==1}
        assert len(forced)==t*len(ins)
        assert not any(e<=(ref-forced)|ins for e in f0)
    assert not any(e<=other-{'y'} for e in conflicts(vertices-k,edges))
    def solve(ground,weights):
        # Compute exact conditional ranks by fixing just the hub and labels.
        f = conflicts(ground,edges)
        @lru_cache(None)
        def best(available,clauses):
            if not clauses:
                return sum(weights.get(x,1) for x in available)
            if any(not e for e in clauses):
                return -10**5
            # Split the remaining incidence graph into independent components.
            part = set(next(iter(clauses)))
            while True:
                more = set().union(*(e for e in clauses if e&part))
                if more==part:
                    break
                part = more
            if part!=available:
                left = frozenset(e for e in clauses if e<=part)
                return best(frozenset(part),left)+best(available-part,clauses-left)
            x = max(min(clauses,key=len),key=lambda v:sum(v in e for e in clauses))
            return max(best(available-{x},frozenset(e for e in clauses if x not in e)),
                       weights.get(x,1)+best(available-{x},frozenset(e-{x} for e in clauses)))
        fixed = (labels|{'y'})&ground
        def values():
            for choose in subsets(fixed):
                rows = frozenset(e-choose for e in f if not e&(fixed-choose))
                yield choose,sum(weights.get(x,1) for x in choose)+best(ground-fixed,rows)
        return dict(values())
    base = solve(vertices,{})
    assert max(base.values())==cap
    assert all(max(v for s,v in base.items() if x in s)==cap for x in labels|{'y'})
    assert all(v<=cap-(t-1)*len(s&labels) for s,v in base.items() if 'y' in s)
    assert max(solve(vertices-k,{}).values())==cap-1
    assert max(solve(vertices-k,dict.fromkeys(labels,t)).values())==cap-1
    assert 4*(t-1)-len(k)==t-3


if __name__=='__main__':
    rng = Random(151)
    rows = []
    for _ in range(60):
        v = frozenset(range(7))
        e = {frozenset(p) for p in combinations(v,2) if rng.random()<.38}
        if not any(all(frozenset(p) in e for p in combinations(a,2))
                   for a in combinations(v,4)):
            rows.append(trial(v,e))
    for t in (4,5,9):
        control(t)
    print("Supports, clearings, positive bonuses:",*map(sum,zip(*rows)))
