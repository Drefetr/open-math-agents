"""Small local checks for RequestTrees.md. No Ramsey table or first failure."""
from itertools import combinations
from random import Random
from cut_rewiring import conflicts, edge, powers, safe


def inside(edges, points):
    return {e for e in edges if e<=points}


def verify(p, old, links, parent, rows, q):
    # Nonroot child i represents the edge labelled -i.
    u, nodes = set(links), set(rows)
    roots = nodes-set(parent)
    assert u=={-i for i in parent} and not (p & (u|nodes) or u & nodes)
    def root(i):
        while i in parent:
            i = parent[i]
        return i
    assert all(e<=roots for e in q)
    assert all(not (rows[i]&rows[j]) for i,j in map(tuple,q))
    assert conflicts(roots,q)==q
    h = old | {edge(x,y) for x in u for y in links[x]}
    f = old | q | {edge(i,y) for i in nodes for y in rows[i]}
    bad, new = conflicts(p|u,h), conflicts(p|nodes,f)
    def clique_free(v,g):
        return all(not all(edge(x,y) in g for x,y in combinations(s,2))
                   for s in combinations(v,4))
    if not clique_free(p|u,h) or not clique_free(p|nodes,f):
        return None
    if inside(bad,p)!=inside(new,p):
        return None
    def full(i,x):
        return links[x]<=rows[i] and all(edge(i,y) in new
                 for y in links[x] if edge(x,y) in bad)
    if any(not full(i,-i) or (i in parent.values() and not full(j,-i))
           for i,j in parent.items()):
        return None
    def charge(r):
        return len(set().union(*inside(old,r)))
    assert len(f-new)-len(h-bad)==sum(map(charge,rows.values()))-sum(map(charge,links.values()))
    source = set(safe(p|u,h))
    target = safe(p|nodes,f)
    def available(t):
        return {x for x in u if t|{x} in source}
    # Check the exchange rule on the entire local domain.
    for t in source:
        if not t<=p:
            continue
        for i,j in parent.items():
            if not inside(new,t|{j}) and -i not in available(t):
                if not any((t-{y})|{-i} in source for y in t & links[-i]):
                    return None
    required = {d:{x for x in u if root(-x) in d}
                for d in powers(roots) if not inside(q,d)}
    bound = max(len(d)+max(len(s) for s in source if req<=s)
                for d,req in required.items())
    assert max(map(len,target))<=bound
    exchanges = 0
    for s in target:
        t = s & p
        a = available(t)
        d = set()
        for r in roots:
            gain = sum(root(i)==r for i in s & nodes)-sum(root(-x)==r for x in a)
            assert gain<=1
            if gain==1:
                d.add(r)
                assert r in s and all(j in s for j in parent.values() if root(j)==r)
        req = required[frozenset(d)]
        drop = set()
        for x in req-a:
            assert -x not in parent.values() and parent[-x] in s
            drop.add(next(y for y in t&links[x] if (t-{y})|{x} in source))
            exchanges += 1
        result = (t-drop)|a|req
        assert result in source and len(result)>=len(s)-len(d)
    return len(target),exchanges


def sample(rng):
    p = set(range(10,14))
    old = {edge(x,y) for x,y in combinations(p,2) if rng.randrange(3)==0}
    parent = rng.choice([{2:1,3:2,4:3},{2:1,3:1,4:1},{2:1,4:3}])
    q = {edge(1,3)} if 3 not in parent and rng.randrange(2) else set()
    links = {-i:{x for x in p if rng.randrange(3)==0} for i in parent}
    rows = {i:set() for i in range(1,5)}
    for i,j in parent.items():
        rows[i].update(links[-i])
        copied = set(links[-i])
        if i not in parent.values() and copied and rng.randrange(2):
            copied.pop()
        rows[j].update(copied)
    if q and rows[1]&rows[3]:
        q = set()
    return verify(p,old,links,parent,rows,q)


def control(d):
    # Independent sets can be optimized on the five class supports.
    weights = [1,d+1,d+1,1,1]
    cycle = {edge(i,(i+1)%5) for i in range(5)}
    choices = safe(set(range(5)),cycle)
    size = lambda s: sum(weights[i] for i in s)
    assert max(map(size,choices))==d+2
    assert max(size(s) for s in choices if {0,3}<=s)==2
    assert all(any(not s&t and size(t)==d+2 for t in choices) for s in choices)
    # Two copies with the four requests replaced by five sites on a path.
    old = {(i,j) for i in (0,1) for j in (1,2,4)}
    e = {edge((i,1),(i,2)) for i in (0,1)}
    path = [(0,0),(1,0),(0,3),(1,3)]
    for i,(a,b) in enumerate(path):
        for x in (i,i+1):
            e.update(edge(x,y) for y in old if y[0]==a and edge(b,y[1]) in cycle)
    assert max(sum(1 if isinstance(x,int) else weights[x[1]] for x in s)
               for s in safe(old|set(range(5)),e))<=2*(d+2)


if __name__=='__main__':
    rng = Random(151)
    trials = [sample(rng) for _ in range(180)]
    valid = [t for t in trials if t is not None]
    # Two simultaneous exchanges on tips of disjoint triangles.
    p = {10,11,12,13}
    z = verify(p,{edge(10,11),edge(12,13)},{-2:{10,11},-3:{12,13}},
               {2:1,3:1},{1:set(),2:{10,11},3:{12,13}},set())
    assert z and z[1]>=2
    for d in (1,2,9):
        control(d)
    print(len(valid),'valid random forests,',sum(a for a,b in valid),
          'selections,',sum(b for a,b in valid),'leaf exchanges')
    print('Simultaneous exchanges and weighted controls passed')
