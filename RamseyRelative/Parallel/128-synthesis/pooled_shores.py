"""Finite checks of PooledShores. Uses no Ramsey table."""
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets

rng = Random(151)


def capacity(s, choices, bad):
    return max(len(u) for u in choices if safe(u | s, bad))


def compress(p, s, bad):
    # Preserve failures of single points and every pair tipped by S.
    keep = set()
    for x in p:
        c = next((c for c in bad if x in c and c <= s | {x}), None)
        if c:
            keep.update(c & s)
    for xy in pairs(p):
        c = next((c for c in bad if xy < c <= s | xy), None)
        if c:
            keep.update(c & s)
    assert len(keep) <= 2*len(p)+len(p)*(len(p)-1)//2
    return keep


def physical():
    # One group. Class presence is sufficient, leaves never block returns.
    a, b, z, private = set(), set(), {'Z0','Z1'}, {}
    g = {e('HA','HB'),e('Z0','Z1')}
    for j in range(2):
        u,x,y,v = [f'{c}{j}' for c in 'uxyv']
        a |= {u,y}
        b |= {x,v}
        g.update([e(u,x),e(x,y),e(y,v),e(f'Z{j}',u),e(f'Z{j}',v)])
        for side, name, letters, opp in [
                ({u,y},'HA','ps','HB'), ({x,v},'HB','qd','HA')]:
            for i in side:
                g.add(e(i,name))
            l,r = letters
            g.add(e(l+str(j),r+str(j)))
            for c in letters:
                k = c+str(j)
                private.setdefault(c,set()).add(k)
                g.update(e(k,i) for i in side | {opp})
    p = a | b
    w = set.union(*private.values()) | z | {'HA','HB'}
    f = conflicts(p|w,g)
    ext = conflicts(w,g)
    choices = subsets(p)
    all_private = set.union(*private.values())
    assert safe(all_private,ext) and capacity(all_private,choices,f)==0
    assert all(capacity({k},choices,f)==3 for k in z)
    assert all(not safe({x,'HA'},f) for x in a)
    assert all(not safe({x,'HB'},f) for x in b)
    for j in range(2):
        path = {c+str(j) for c in 'uxyv'}
        assert capacity({f'Z{j}'},subsets(path),f)==1
    tests = list(private.values())
    assert all(safe(t,g) for t in tests)
    # A triangle-free 8-site template on one group, all labels installed.
    sites = set(range(8))
    q = {e(i,(i+d)%8) for i in sites for d in (1,4)}
    assert conflicts(sites,q)==q
    labels = {0,2,5}
    assert safe(labels,q) and max(len(j) for j in subsets(sites) if safe(j,q))==3
    rows = {}
    for v in sites:
        color = 3 if v in labels else next(i for i,l in enumerate(sorted(labels))
                                             if e(v,l) in q)
        rows[v] = tests[color]
    assert all(not rows[x]&rows[y] for x,y in q)
    new = {c for c in g if c<=w} | q | {e(v,x) for v in sites for x in rows[v]}
    out = conflicts(sites|w,new)
    assert all(c in out for c in new if c & sites)
    joint = traces = 0
    for s in subsets(w):
        if not safe(s,ext):
            continue
        c = capacity(s,choices,f)
        assert capacity(compress(p,s,f),choices,f)==c
        assert c>=3 or all(t & s for t in tests)
        traces += 1
        passed = {v for v in sites if not s & rows[v]}
        for j in subsets(passed):
            if safe(j,q):
                assert safe(j|s,out) and len(j)<=c
                joint += 1
    return traces,joint


def grouping():
    checks = mixed = 0
    for _ in range(100):
        sites = set(range(10))
        q = set()
        for pair in pairs(sites):
            x,y = pair
            if rng.random() < .4 and not any(
                    e(x,z) in q and e(y,z) in q for z in sites-pair):
                q.add(pair)
        labels = max((j for j in subsets(sites) if safe(j,q)),key=len)
        group = {l:rng.randrange(3) for l in labels}
        users = {}
        for x in sites:
            req = {x} if x in labels else {l for l in labels if e(x,l) in q}
            pick = {}
            for l in req:
                pick[group[l]] = ('extra',group[l]) if x in labels else l
            users[x] = pick
            mixed += len(pick)<len(req)
        assert all(not set(users[x].values()) & set(users[y].values()) for x,y in q)
        for j in subsets(sites):
            if safe(j,q):
                touched = set().union(*(users[x].keys() for x in j))
                assert len(j)<=sum(group[l] in touched for l in labels)
                checks += 1
    assert mixed
    return checks,mixed


def recompute():
    shortages = crosses = changes = 0
    for _ in range(75):
        w = set(range(8))
        groups = [{8,9},{10,11}]
        v = w | set.union(*groups)
        graph = {p for p in pairs(v) if p&w and rng.random()<.25}
        try:
            bad = conflicts(v,graph)
        except AssertionError:
            continue
        initial = conflicts(w,graph)
        used = set()
        while w:
            tests = [set() for _ in range(4)]
            for x in sorted(w):
                i = rng.randrange(4)
                if safe(tests[i]|{x},graph):
                    tests[i].add(x)
            current = conflicts(w,graph)
            failures = [(i,s) for i,t in enumerate(tests)
                        for s in subsets(w-t) if safe(s,current)
                        and capacity(s,subsets(groups[i//2]),bad)<2]
            if failures:
                i,s = rng.choice(failures)
                removed = compress(groups[i//2],s,bad)
                assert safe(removed,initial) and not removed&tests[i]
                assert capacity(removed,subsets(groups[i//2]),bad)<2
                shortages += 1
            else:
                edges = [(e(i,j),e(x,y)) for i in (0,1) for j in (2,3)
                         for x in tests[i] for y in tests[j] if e(x,y) in graph]
                options = [(p,c) for p,c in edges if p not in used]
                if not options:
                    assert all(p in used for p,c in edges)
                    break
                p,removed = rng.choice(options)
                used.add(p)
                crosses += 1
            assert removed and removed <= w
            w -= removed
            changes += int(bool(w))
    assert min(shortages,crosses,changes)>0
    return shortages,crosses,changes


if __name__ == '__main__':
    print("exterior traces, joint returns:", physical())
    print("independent selections, thinned requests:", grouping())
    print("shortages, cross edges, fresh choices:", recompute())
