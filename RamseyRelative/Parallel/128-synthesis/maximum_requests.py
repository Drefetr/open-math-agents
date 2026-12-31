"""Local tests for MaximumRequests.md. No Ramsey tables."""
from itertools import combinations
from random import Random
from boundary_forests import matching
from cut_rewiring import edge, powers, safe


def union(rows, s):
    return set().union(*(rows[z] for z in s))


def local(rng, a):
    roots, u, w = set(range(a)), {3,4,5}, {6,7,8,9}
    d = {z:{x for x in roots if rng.random()<.62} for z in u}
    if a==1:
        d = {z:{0} for z in u}
    rows = {z:{x for x in w if rng.random()<.32} for z in u}
    old = {edge(x,y) for x,y in combinations(w,2) if rng.random()<.4}
    g = old | {edge(z,x) for z in u for x in d[z]|rows[z]}
    if any(all(edge(i,j) in g for i,j in combinations(s,2))
           for s in combinations(w|u,4)):
        return None
    original = set(safe(roots|u|w,g))
    assert all(t|roots in original for t in safe(w,old))
    cap = max(map(len,original))
    k = cap-a
    p = {x for x in w if rng.random()<.85}
    rem = {e for e in old if e<=p}
    sets = powers(u)
    h = {s:len(s)-matching([d[z] for z in s]) for s in sets}
    f = {s:len(s)-matching([d[z]-{0} for z in s]) for s in sets}
    circuits = [s for s in sets if f[s] and all(not f[s-{z}] for z in s)]
    def cyclic(s):
        return set().union(*(c for c in circuits if c<=s))==s
    options = [s for s in sets if f[s] and
               not any(e<=union(rows,s) for e in rem)]
    if rng.choice([True,False]):
        options = [s for s in options if cyclic(s)]
    rng.shuffle(options)
    groups, js = {}, {}
    for s in options:
        if any(sum(q<=b for q in groups.values())>=f[b] for b in sets if s<=b):
            continue
        j = union(rows,s)&p
        ext = [q for q in powers(p) if j<=q and not any(e<=q for e in rem)]
        i = 10+len(groups)
        groups[i],js[i] = s,rng.choice(ext)
    out = rem | {edge(i,x) for i in js for x in js[i]}
    choices = safe(p|set(js),out)
    assert max(map(len,choices))<=k+1
    records, forced = set(), 0
    for t in safe(p,rem):
        l = {z for z in u if not rows[z]&t}
        idx = {i for i in js if not js[i]&t}
        v = frozenset(union(groups,idx))
        assert len(idx)<=f[v]<=f[frozenset(l)]<=h[frozenset(l)]+1<=k-len(t)+1
        if len(t)+len(idx)!=k+1:
            continue
        records.add(t|idx)
        assert idx=={i for i in groups if groups[i]<=l}
        best = [y for y in powers(v) if len(y)-len(union(d,y)-{0})==f[v]]
        assert best
        for y in best:
            decoded = t|y|(roots-union(d,y))
            assert decoded in original and len(decoded)==cap and 0 not in decoded
        if all(cyclic(groups[i]) for i in idx):
            assert best==[v]
            assert matching([d[z]-union(d,v) for z in l-v])==len(l-v)
            forced += 1
    assert records=={q for q in choices if len(q)==k+1}
    return len(records),forced


def control(t):
    # One bit per end. Each coordinate gives one disjoint old edge.
    labels = set(range(2*t))
    rows = {i:{2*j+i%2 for j in range(t)} for i in labels}
    k = t
    for x,y in combinations(sorted(labels),2):
        if x//2==y//2:
            continue
        rows[x].add(2*k)
        rows[y].add(2*k+1)
        k += 1
    def cost(points):
        return sum(2*j in points and 2*j+1 in points for j in range(k))
    for s in powers(labels):
        loss = cost(union(rows,s))
        assert loss>=len(s)-1
        if any(i^1 in s for i in s):
            assert loss>=len(s)
    # Test all relevant old deletion patterns on the smallest control.
    if t==2:
        for cut in powers(range(2*k)):
            compatible = sum(cost((rows[i]|rows[j])-cut)==0
                             for i,j in combinations(labels,2))
            assert compatible<=len(cut)
    cut = set(range(0,2*t,2))
    js = {i:(rows[i]|rows[i^1])-cut for i in labels}
    assert all(cost(j)==0 for j in js.values())
    # Exact output rank by optimizing each independent old edge separately.
    assert max(len(s)+k-cost(cut|union(js,s)) for s in powers(labels))==k


def cycle_check(n):
    # A matching of n-1 edges. Label i sees the first i right ends
    # and the remaining left ends. Removing all left ends makes a clique
    # of compatible rows. Its directed cycle forces all n labels.
    u = set(range(n))
    w = set(range(n,3*n-2))
    p = set(range(n+1,3*n-2,2))
    old = {edge(x,x+1) for x in w-p}
    rows = {i:{n+2*j+int(j<i) for j in range(n-1)} for i in u}
    g = old | {edge(i,x) for i in u for x in rows[i]|{-1}}
    original = safe(w|u|{-1},g)
    assert max(map(len,original))==n
    js = {i:(rows[i]|rows[(i+1)%n])&p for i in u}
    out = {edge(i,x) for i in u for x in js[i]}
    records = [s for s in safe(p|u,out) if len(s)==n]
    assert records==[u] and records[0] in original
    assert all(len(s)<n for s in safe(p|(u-{0}),{e for e in out if 0 not in e}))


if __name__=='__main__':
    rng = Random(151)
    for a in (1,2,3):
        cases = [local(rng,a) for _ in range(75)]
        counts = [c for c in cases if c is not None]
        assert sum(y for x,y in counts)>0
        print(a,'roots:',len(counts),'cases,',sum(x for x,y in counts),
              'records,',sum(y for x,y in counts),'circuit records')
    for t in (2,3,5):
        control(t)
    for n in (2,3,4,5):
        cycle_check(n)
    print('Partner and cycle controls passed')
