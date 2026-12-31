"""Small local checks for BoundaryForests.md. No Ramsey values required."""
from itertools import combinations
from random import Random
import networkx as nx
from cut_rewiring import edge, powers


def matching(rows):
    possible = {frozenset()}
    for row in rows:
        possible |= {s | {x} for s in possible for x in row-s}
    return max(map(len, possible))


def partitions(items):
    if not items:
        yield []
        return
    e, *tail = items
    for p in partitions(tail):
        yield [[e]] + p
        for i,q in enumerate(p):
            yield p[:i]+[q+[e]]+p[i+1:]


def local(rng):
    u = set(range(4))
    subsets = powers(u)
    w = set(range(4,9))
    rows = {i:{x for x in w if rng.randrange(3)==0} for i in u}
    g = {edge(x,y) for x,y in combinations(w,2) if rng.randrange(3)==0}
    compatible = [s for s in subsets if not any(
        e <= set().union(*(rows[i] for i in s)) for e in g)]
    d = {i:{j for j in (-1,-2,-3) if rng.randrange(2)} for i in u}
    h = {s:len(s)-matching([d[i] for i in s]) for s in subsets}
    assert all(h[s]==max(len(t)-len(set().union(*(d[i] for i in t)))
                         for t in subsets if t<=s) for s in subsets)
    def fits(groups, allowance):
        return all(sum(q<=s for q in groups)<=allowance[s] for s in subsets)
    for _ in range(10):
        groups = [rng.choice(compatible) for _ in range(rng.randrange(5))]
        assert fits(groups,h)==all(matching([q-s for q in groups])==len(groups)
                                   for s in subsets if h[s]==0)
    for b in range(4):
        cost = {s:max(0,len(s)-b) for s in subsets}
        edges = [s for s in compatible if len(s)==b+1]
        rng.shuffle(edges)
        picked = []
        for e in edges:
            if fits(picked+[e],cost):
                picked.append(e)
        assert len(picked)==min(sum(len(set().union(*q))-b for q in p)
                                for p in partitions(edges))
        # Also optimize directly over arbitrary repeated maximal groups.
        maximal = [q for q in compatible if len(q)>b and
                   not any(q<t for t in compatible)]
        def opt(groups,start):
            best = len(groups)
            for i in range(start,len(maximal)):
                trial = groups+[maximal[i]]
                if fits(trial,cost):
                    best = max(best,opt(trial,i))
            return best
        assert opt([],0)==len(picked)


def control(t):
    u = set(range(2*t))
    rows = {i:{'x' if i%2==0 else ('y',i//2)} for i in u}
    old = {edge('x',('y',i)) for i in range(t)}
    paths = {}
    for i,j in combinations(sorted(u),2):
        if i//2==j//2:
            a,b = 'x',('y',i//2)
        else:
            a,b = (i,j),(j,i)
            old.add(edge(a,b))
            rows[i].add(a)
            rows[j].add(b)
        paths[i,j],paths[j,i] = (a,b),(b,a)
    w = set().union(*old)
    g = old | {edge(i,x) for i in u for x in rows[i]|{'r'}}
    graph = nx.Graph(list(map(tuple,g)))
    assert not any(nx.triangles(graph).values())
    for i in u:
        used = set()
        for j in u-{i}:
            a,b = paths[i,j]
            assert edge(a,b) in old and a in rows[i] and b in rows[j]
            assert not used & {a,b}
            used.update((a,b))
    def alpha(p):
        h = nx.Graph()
        h.add_nodes_from(p)
        h.add_edges_from(tuple(e) for e in old if e<=p)
        return len(p)-len(nx.max_weight_matching(h,maxcardinality=True))
    k = alpha(w)
    assert k==len(old)
    def avail(s):
        return w-set().union(*(rows[i] for i in s))
    assert max(len(s)+alpha(avail(s)) for s in powers(u))<=k+1
    for i in range(t):
        assert not any(e <= (rows[2*i]|rows[2*i+1])-{'x'} for e in old)
    assert max(len(q)+alpha(avail({j for i in q for j in (2*i,2*i+1)})-{'x'})
               for q in powers(range(t)))<=k


if __name__ == '__main__':
    rng = Random(151)
    for _ in range(80):
        local(rng)
    for t in (2,3,4):
        control(t)
    print('80 matching and partition comparisons, 3 forest controls passed')
