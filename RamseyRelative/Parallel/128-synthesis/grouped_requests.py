"""Local projection and hierarchy tests for GroupedRequests.md."""
from itertools import combinations
from functools import lru_cache
from random import Random
from cut_rewiring import safe, conflicts, powers, edge
from joint_pool import inside, minimal, blocked, row_pairs
from boundary_forests import matching


def template(b):
    n = (0,2,5,8)[b]
    edges = {edge(i,(i+1)%n) for i in range(n)}
    if b==3:
        edges.update(edge(i,i+4) for i in range(4))
    sets = safe(set(range(n)),edges)
    assert conflicts(set(range(n)),edges)==edges
    assert max(map(len,sets))==b
    labels = next(x for x in sets if len(x)==b)
    return edges, labels, sets


def site_test(rows,g):
    edges, labels, sets = template(len(rows))
    pairs = dict(zip(sorted(labels),rows.values()))
    def seen(i):
        return {j for j in labels if i==j or edge(i,j) in edges}
    adj = {i:pairs[i][1] if i in labels else
           set().union(*(pairs[j][0] for j in seen(i))) for i in set().union(*edges)}
    assert all(not inside(g,r) for r in adj.values())
    assert all(not adj[i]&adj[j] for i,j in map(tuple,edges))
    for group in sets:
        assert len(set().union(*(seen(i) for i in group)))>=len(group)
    return adj,sets


def feasible(group,tests,pairs,g):
    def search(todo,rows,primary,secondary):
        if not todo:
            return rows
        i = todo[0]
        for x,y in pairs:
            if x&(primary|secondary) or y&primary or inside(g,x|primary):
                continue
            if all(x&t and y&t for t in tests[i]):
                result = search(todo[1:],dict(list(rows.items())+[(i,(x,y))]),
                                x|primary,y|secondary)
                if result is not None:
                    return result
        return None
    return search(list(group),{},set(),set())


def hierarchy(g,h,rng):
    v = set(range(6))
    pool = frozenset(range(3))
    labels = [frozenset([i]) for i in pool]+[frozenset([0,1]),pool,pool]
    # Leaves, merger of 0 and 1, merger with 2, return of all three.
    weights = [2,2,2,1,1,4]
    bad = conflicts(v,g)
    original = set(safe(v,g))
    c = max(map(len,original))
    assert h<=c-2
    success = {}
    ok, free = {}, {}
    for w in powers(v):
        old = inside(g,w)
        choices = safe(w,old)
        pairs = row_pairs(w,old)
        tests = {i:blocked(choices,bad,i,h) for i in pool-w}
        for b in powers(pool-w)[1:]:
            ok[b,w] = feasible(b,tests,pairs,old) is not None
            free[b,w] = not any(tests[i] for i in b)
        for j,b in enumerate(labels):
            if w&b:
                continue
            if j==5:
                success[j,w] = not any(tests.values())
                continue
            rows = feasible(b,tests,pairs,old)
            success[j,w] = rows is not None
            if rows is None:
                continue
            adj,sets = site_test(rows,old)
            for t in choices:
                available = sum(not inside(bad,t|{i}) for i in b)
                miss = {i for i in adj if not adj[i]&t}
                best = max(len(s) for s in sets if s<=miss)
                assert best+len(t)<=c
                if len(t)>=h:
                    assert best<=available
    lists = [minimal(w for w in powers(v-b) if not success[j,w])
             for j,b in enumerate(labels)]
    def profit(o):
        return sum(weights[j] for j,b in enumerate(labels)
                   if b<=o and success[j,frozenset(v-o)])-len(o)
    opt = max(powers(v),key=profit)
    assert profit(opt)>=0
    for aim in (True,False):
        left = []
        for j,b in enumerate(labels):
            neighbours = set(b)
            for s in lists[j]:
                neighbours.add(rng.choice(tuple((s&opt or s) if aim else s)))
            left.extend([neighbours]*weights[j])
        deficit = sum(weights)-matching(left)
        assert deficit<=profit(opt)
        if aim:
            assert deficit==profit(opt)
    # Formula (6) with synthetic return values, avoiding any Ramsey table.
    # Optimize directly by set partition recursion, then recover a maximizing
    # hierarchy and check the projected matching on its own support lists.
    value = [0,2,5,8]
    refund = [0,4,9,12]
    @lru_cache(None)
    def plan(remaining,w,allow):
        if not remaining:
            return (0,[])
        i = min(remaining)
        best = plan(remaining-{i},w,allow)
        for b in powers(remaining):
            if i not in b:
                continue
            for tag in (False,True):
                if not (free[b,w] and allow if tag else ok[b,w]):
                    continue
                score,parts = plan(remaining-b,w,allow and not tag)
                score += (refund if tag else value)[len(b)]
                if score>best[0]:
                    best = score,[(b,tag)]+parts
        return best
    def gain(w):
        return plan(pool-w,w,True)[0] - len(v-w)
    w = max(powers(v),key=gain)
    parts = plan(pool-w,w,True)[1]
    copies = []
    def add(b,cost,table):
        certs = minimal(z for z in powers(v-b) if not table[b,z])
        nb = b|{rng.choice(tuple(s-w or s)) for s in certs}
        copies.extend([nb]*cost)
    for i in pool:
        add(frozenset([i]),2,ok)
    for b,tag in parts:
        add(b,value[len(b)]-2*len(b),ok)
        if tag:
            add(b,refund[len(b)]-value[len(b)],free)
    assert len(copies)-matching(copies)==gain(w)
    return profit(opt)


def contact_test(rng):
    # Fixed rows, three labels. Compare every cut of the bonus tree
    # to the best actual deletion, and test adversarial projections.
    v = set(range(6))
    g = {edge(i,j) for i,j in combinations(v,2) if rng.random()<.3}
    pairs = row_pairs(v,g)
    r = [rng.choice(pairs) for i in range(3)]
    def conflicts_for(block):
        out = set()
        for i in block:
            for j in block-{i}:
                out.update(frozenset([x]) for x in r[i][0]&(r[j][0]|r[j][1]))
                out.update(edge(x,y) for x in r[i][0] for y in r[j][0] if edge(x,y) in g)
        return out
    lists = [conflicts_for({0,1}),conflicts_for({0,1,2})]
    def profit(x):
        return sum(all(x&s for s in fam) for fam in lists)-len(x)
    opt = max(powers(v),key=profit)
    left = [{rng.choice(tuple(s&opt or s)) for s in fam} for fam in lists]
    assert 2-matching(left)==profit(opt)


def control(b,q):
    g,primary,secondary,labels,tips = set(),[],[],set(),set()
    for i in range(b):
        u = ('label',i)
        labels.add(u)
        x,y = set(),set()
        for j in range(q+2):
            w = ('tip',i,j)
            base = [(i,j,r) for r in range(5 if j<q else 2)]
            g.update(edge(a,z) for a,z in zip(base,base[1:]+base[:1]))
            g.update(edge(a,z) for a in (u,w) for z in base)
            if j<q:
                tips.add(w)
                assert all(not all(s&e for e in inside(g,set(base)))
                           for s in safe(set(base),inside(g,set(base))))
            else:
                x.add(base[0])
                y.add(base[1])
        primary.append(x)
        secondary.append(y)
    for i in range(5):
        a,z = (i,q,1),((i+1)%5,q,1)
        g.update((edge(a,z),edge(a,('cross',i)),edge(z,('cross',i))))
    v = set().union(*g)
    assert all(len(e)==3 for e in conflicts(v,g))
    assert all(not inside(g,{z for z in v-e if all(edge(z,x) in g for x in e)}) for e in g)
    old = inside(g,v-labels-tips)
    bad = conflicts(v-labels-tips,old)
    assert not inside(old,set.union(*primary))
    for i in range(b):
        ends = {x for x in v-labels-tips if edge(x,('label',i)) in g}
        active = inside(old,ends)-bad
        assert len(active)==2
        assert all(e&primary[i] and e&secondary[i] for e in active)


if __name__=='__main__':
    rng = Random(151)
    cases = []
    for _ in range(36):
        g = {edge(i,j) for i,j in combinations(range(6),2)
             if j>=3 and rng.random()<.42}
        if any(len(inside(g,set(q)))==6 for q in combinations(range(6),4)):
            continue
        c = max(map(len,safe(set(range(6)),g)))
        for h in {1,c-2}:
            cases.append(hierarchy(g,h,rng))
    for _ in range(80):
        contact_test(rng)
    control(5,2)
    print(len(cases),'hierarchy tests, 80 contact tests and marked control passed')
