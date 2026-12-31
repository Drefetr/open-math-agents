"""Local implication tests for LiveBoundary.md. No Ramsey table."""
from itertools import combinations
from random import Random
import networkx as nx
from cut_rewiring import edge, conflicts, powers, safe
from quadratic_witnesses import selector


def inside(g, v):
    return {e for e in g if e <= v}


def check_cover(v, h, targets, sites, k):
    records = {e | {z} for e in targets for z in sites
               if all(edge(z,x) in h for x in e)}
    for cut in powers(v):
        if any(not cut & r for r in records):
            continue
        assert max(map(len, safe(v-cut, inside(h,v-cut)))) <= k


def check(a, u, p, g):
    v = u | p
    bad = conflicts(v | a, g)
    bare = {e for e in bad if len(e)==2}
    if any(all(edge(i,j) in g for i,j in combinations(q,2))
           for q in combinations(a|v,4)):
        return 0
    if any(e & a for e in bare):
        return 0
    old = inside(g,p)
    if any(any(e <= a|t for e in bad) for t in safe(p,old)):
        return 0
    k = max(len(t) for t in powers(v) if not any(e <= a|t for e in bad))
    targets = {e for e in old if any(e|{i} in bad for i in a)}
    assert targets <= conflicts(p,old)
    start = set(old)
    for z in u:
        link = {x for x in p if edge(z,x) in g}
        f = {x for x in link if edge(z,x) in bare or
             any(frozenset((z,x,i)) in bad for i in a)}
        if inside(g,f):
            return 0
        blocked = {x for x in link-f if any(edge(x,y) in g for y in f)}
        if any(e & blocked and any(e|{w} in bad for w in v-e-{z})
               for e in inside(g,link-f)):
            return 0
        start.update(edge(z,x) for x in link-blocked)

    def free(h):
        return [t for t in safe(v,h) if len(t)==k+1 and not inside(targets,t)]

    assert not free(start)
    # Single deletions alone need not find an inclusion minimum.
    h = next(old|b for b in powers(start-old) if not free(old|b))
    check_cover(v,h,targets,u,k)
    for contact in h-old:
        t = free(h-{contact})[0]
        assert contact <= t
        z, = contact & u
        x, = contact & p
        row = {w for w in p if edge(w,z) in h}
        if any(edge(w,x) in h for w in row-{x}):
            assert any(edge(w,x) in h and edge(w,x) not in targets
                       for w in (row & t)-{x})
    return 1


def control(lengths):
    link, targets = set(), set()
    n = 0
    for size in lengths:
        link.update(edge(i,i+1) for i in range(n,n+size-1))
        targets.add(edge(n,n+size-1))
        n += size
    link |= targets | {edge(0,lengths[0])}
    demands = link-targets
    points = set(range(n))
    tree = nx.Graph(list(map(tuple,demands)))
    assert nx.is_tree(tree)
    ports, sg, marks = selector(len(demands),'s')
    tips = {e:('tip',i) for i,e in enumerate(demands)}
    leaves = {x:('leaf',x) for x in points|set(tips.values())}
    roots = {e:('root',i) for i,e in enumerate(targets)}
    g = link | sg | {edge(x,y) for x,y in leaves.items()}
    for e,r in (tips | roots).items():
        g.update(edge(r,x) for x in e)
    for e,m in zip(demands,marks):
        g.update(edge(m,leaves[x]) for x in e)
    g.update(edge('z',x) for x in points)
    v = set().union(*g)
    bad = conflicts(v,g)
    assert {e for e in bad if len(e)==3} == (
        {e|{'z'} for e in link} | {e|{r} for e,r in (tips|roots).items()})
    assert all(edge(x,y) in bad for x,y in leaves.items())
    # Construct each single-port maximum, extending across subdivided edges.
    for j,e in enumerate(demands):
        chosen = {marks[j]}
        for i in range(len(marks)):
            if i != j:
                chosen.add(('s','right' if i<j else 'left',i))
            if 0<i<len(marks)-1:
                chosen.add(('s','b' if i>j else 'a',i))
        assert len(chosen)==2*len(marks)-2 and not inside(sg,chosen)
        t = chosen | e | {y for x,y in leaves.items() if x not in e}
        assert not inside(bad,t|set(roots.values()))
        assert inside(link,t)=={e}
    # Exact projected row test using the displayed tops.
    def enough(row):
        iso = row-set().union(*inside(link,row))
        return all(e <= row or e & iso for e in demands)
    assert [r for r in powers(points) if enough(r)] == [points]


if __name__ == '__main__':
    rng = Random(151)
    count = 0
    for i in range(240):
        a, u, p = {0}, {1,2}, {3,4,5,6}
        g = {edge(x,y) for x,y in combinations(a|u|p,2)
             if {x,y} != u and rng.random()<0.36}
        count += check(a,u,p,g)
    assert count
    # Separate nonvacuous cover check with a target and two possible tips.
    h = {edge(0,1)} | {edge(i,j) for i in (0,1,4,5) for j in (2,3)}
    assert [t for t in safe(set(range(6)),h) if len(t)>3] == [{0,1,4,5}]
    check_cover(set(range(6)), h, {edge(0,1)}, {2,3}, 3)
    control((5,7))
    print(count, 'local tests, mixed cover and odd-cycle control passed')
