"""Local tests of CrossSites.md, without searching for first failures."""
from itertools import combinations, product
from random import Random
from cut_rewiring import safe, powers, edge, conflicts
from boundary_forests import matching

rng = Random(151)


def rows_of(i, e):
    return {j:set().union(*(a-{j} for a in e if j in a)) for j in i}


def build(i, e, lists, bare):
    rows = rows_of(i,e)
    out = set(e)
    for d,y in lists.items():
        r = rows[d].union(*(rows[l] for l in y))
        assert not any(rows[d]&rows[l] for l in y)
        out.update(edge(d,l) for l in y)
        out.update(edge(d+100,x) for x in r)
        for j in i if bare else lists:
            if j!=d and not r&rows[j]:
                out.add(edge(d+100,j))
    return out


def small_graph():
    i = set(range(4))
    old = set(range(8))
    e = set()
    for x,y in combinations(old,2):
        if y in i or rng.random()>0.39:
            continue
        a = edge(x,y)
        if not any(all(edge(u,v) in e|{a} for u,v in combinations(t,2))
                   for t in combinations(old,4)):
            e.add(a)
    return i,old,e


def ranks():
    for _ in range(35):
        i,old,e = small_graph()
        d = set(rng.choice(powers(i)[1:]))
        rows = rows_of(i,e)
        out = build(i,e,{x:set() for x in d},True)
        v = old | {x+100 for x in d}
        orig = set(safe(old,e))
        full = safe(v,out)
        def private(t):
            return {x for x in t&d if all(rows[x]&rows[y] for y in t&i-{x})}
        assert max(map(len,full))==max(len(t)+len(private(t)) for t in orig)
        bad = conflicts(old,e)
        assert all(not any(a<=t|{x+100 for x in private(t)} for a in conflicts(v,out))
                   for t in list(orig)[:3])
        assert all(((s&old) | {x-100 for x in s-old}) in orig for s in full)
        if all(not rows[a]&rows[b] for a,b in combinations(i,2)):
            k = max(map(len,orig))
            for y in powers(old):
                for s in full:
                    if len(s)>k and not y&s:
                        t = s&old
                        assert len(t)==k and len(t&i)==1 and not t&y
        assert {a for a in conflicts(v,out) if a<=old}==bad


def decoder():
    counts = [0,0]
    for _ in range(80):
        i,old,e = small_graph()
        bad = conflicts(old,e)
        rows = rows_of(i,e)
        leaves = {0,1}
        opts = {}
        for d in i-leaves:
            opts[d] = []
            for y in powers(leaves)[1:]:
                r = rows[d].union(*(rows[l] for l in y))
                if any(rows[d]&rows[l] for l in y) or any(a<=r for a in bad):
                    continue
                if any(edge(l,x) in bad and any(edge(x,t) in e for t in r)
                       for l in y|{d} for x in r):
                    continue
                opts[d].append(y)
        lists = {d:rng.choice(z) for d,z in opts.items() if z}
        if not lists:
            continue
        out = build(i,e,lists,False)
        v = old | {d+100 for d in lists}
        orig = set(safe(old,e))
        hall = all(len(set().union(*(lists[x] for x in w)))>=len(w)
                   for w in powers(lists)
                   if not any(edge(x+100,y) in out for x in w for y in w))
        direct = True
        for s in safe(v,out):
            t = s&old
            sites = {x-100 for x in s-old}
            assert t.union(*(lists[x]|{x} for x in sites)) in orig
            if matching([(lists[x]|{x})-t for x in sites])!=len(sites):
                direct = False
        assert hall==direct
        counts[hall] += 1
    assert all(counts)
    return counts


def domination():
    i = set(range(5))
    for _ in range(12):
        k = {edge(x,y) for x,y in combinations(i,2) if (x-y)%2==0 or rng.randrange(2)}
        adj = rows_of(i,k)
        gamma = min(len(l) for l in powers(i) if all(adj[x]&l for x in i-l))
        old = i | {x+10 for x in i}
        e = {edge(x,x+10) for x in i}
        e.update(edge(x+10,y+10) for x,y in combinations(i,2) if edge(x,y) not in k)
        orig = max(map(len,safe(old,e)))
        best = 0
        for leaves in powers(i):
            d = i-leaves
            if all(adj[x]&leaves for x in d):
                best = max(best,len(d))
                lists = {x:{min(adj[x]&leaves)} for x in d}
                out = build(i,e,lists,False)
                v = old | {x+100 for x in d}
                assert conflicts(v,out)==out
                assert max(map(len,safe(v,out)))<=orig
        assert best==len(i)-gamma


def overlap_cycle():
    # The centres have the intersection graph C5.
    i = set(range(7))
    e = {edge(x,7+x) for x in range(5)}|{edge((x+1)%5,7+x) for x in range(5)}
    v = set(range(12))
    for b in (1,2):
        out = build(i,e,{x:set(range(5,5+b)) for x in range(5)},False)
        assert conflicts(v|set(range(100,105)),out)==out
        enough = all(len(w)<=b for w in powers(range(5))
                     if not any(edge(x+100,y) in out for x in w for y in w))
        assert enough==(b==2)


def price():
    # One common leaf, disjoint from all centres. A shared point can
    # alternatively be hit once or resolved by dropping centres.
    for _ in range(20):
        centres = set(range(4))
        points = set(range(5,9))
        rows = {c:set(rng.choice(powers(points))) for c in centres}
        records = [(a,b,x) for a,b in combinations(centres,2)
                   for x in rows[a]&rows[b]]
        direct = max(len(r)-len(y) for r in powers(centres) for y in powers(points)
                     if all(not ((rows[a]&rows[b])-y) for a,b in combinations(r,2)))
        def value(proj):
            return matching([{x for d,x in proj if d==c} for c in centres])
        opts = [[(a,x),(b,x)] for a,b,x in records]
        assert direct == len(centres)-min(map(value,product(*opts)))


def separation():
    # Representative copies of the repeated obstructions.
    i = set(range(5))
    hub = 4
    centres = i-{hub}
    h = set()
    n = 5
    for u in i:
        for t in range(5):
            h.update([edge(n+t,n+(t+1)%5),edge(n+t,u),edge(n+t,n+5)])
        n += 6
    for a,b in combinations(centres,2):
        x,y,z,w = range(n,n+4)
        h.update([edge(x,y),edge(y,z),edge(z,x),edge(a,x),edge(a,y),
                  edge(b,z),edge(b,w),edge(z,w)])
        n += 4
    v = set(range(n))
    rows = rows_of(i,h)
    bad = conflicts(v,h)
    assert not h&bad
    for a,b in combinations(i,2):
        assert not rows[a]&rows[b]
        assert any(t<=rows[a]|rows[b] for t in bad)==(hub not in {a,b})
    out = build(i,h,{a:{hub} for a in centres},False)
    v.update(100+a for a in centres)
    added = {e for e in out-h if not e-set(i|{100+a for a in centres})}
    assert conflicts(v,out)&out == added
    ns = rows_of(v,out)
    for a,b in out:
        common = ns[a]&ns[b]
        assert all(not ns[x]&common for x in common)


if __name__ == "__main__":
    ranks()
    print("rejected/accepted lists", decoder())
    domination()
    overlap_cycle()
    price()
    separation()
    print("rank, domination and overlap tests passed")
