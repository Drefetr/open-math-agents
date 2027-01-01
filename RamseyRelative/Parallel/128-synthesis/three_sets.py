"""Deterministic small checks for ThreeSets. Uses only the standard library."""
from itertools import combinations, product
from random import Random


def subsets(a):
    for i in range(len(a)+1):
        yield from map(set, combinations(a, i))


def consistent(vertices, edges):
    adj = {v: [] for v in vertices}
    for u,v,b in edges:
        if u in adj and v in adj:
            adj[u].append((v,b))
            adj[v].append((u,b))
    bit = {}
    for root in vertices:
        if root in bit:
            continue
        bit[root] = 0
        q = [root]
        for u in q:
            for v,b in adj[u]:
                if v not in bit:
                    bit[v] = bit[u]^b
                    q.append(v)
                elif bit[v] != bit[u]^b:
                    return False
    return True


def signed_checks(rng):
    for _ in range(120):
        v = set(range(rng.randrange(1,10)))
        edges = [(rng.choice(sorted(v)),rng.choice(sorted(v)),rng.randrange(2))
                 for j in range(rng.randrange(20))]
        sizes = [(len(s),consistent(s,edges)) for s in subsets(v)]
        d = max(i for i,ok in sizes if ok)
        for r in (1,2,3):
            if len(v)**r > d**(r+1):
                assert any(not ok and i<=2*r+1 for i,ok in sizes)


def compress(a,b,x,edges):
    base = a|b
    adj = {u:set() for u in base}
    links = {u:set() for u in base}
    out = []
    for u,v in edges:
        if u in x and v in x:
            out.append((u,v,1))
        elif u in base and v in base:
            assert (u in a)!=(v in a)
            adj[u].add(v)
            adj[v].add(u)
        else:
            if u in x:
                u,v = v,u
            links[u].add(v)
    while base:
        seen = {base.pop()}
        q = list(seen)
        for u in q:
            for v in adj[u]-seen:
                seen.add(v)
                q.append(v)
        base -= seen
        contacts = [(v,u in a) for u in seen for v in links[u]]
        out.extend((i,j,s^t) for (i,s),(j,t) in combinations(contacts,2))
    return out


def bank(v, edges, conflicts, large):
    count = nonclosest = 0
    for x in v:
        neigh = {i for i in v if frozenset((x,i)) in edges}
        for y,z in combinations(neigh,2):
            if frozenset((y,z)) in edges:
                continue
            def opts(i):
                return [s for s in large if all({x,i}<=e for e in conflicts if e<=s)]
            pairs = list(product(opts(y),opts(z)))
            if not pairs:
                continue
            minimum = min(len(s-u) for s,u in pairs)
            assert minimum>0
            for s,u in pairs:
                t = len(s-u)
                l,r = s-u,u-s
                pl = [g&l for g in conflicts if g<=s]
                pr = [g&r for g in conflicts if g<=u]
                mixed = [list(product(g&l,g&r)) for g in conflicts
                         if g<=s|u and not g<=s and not g<=u]
                assert pl and pr and all(pl+pr+mixed)
                for left,right,h in product(product(*pl),product(*pr),product(*mixed)):
                    count += 1
                    nonclosest += t>minimum
                    assert all(len({j for i,j in h if i in a})>=len(a) for a in subsets(l))
                    for matching in product(*[{j for i,j in h if i==a} for a in l]):
                        if len(set(matching))!=t:
                            continue
                        mate = dict(zip(l,matching))
                        reach = set(left)
                        for _ in range(t):
                            reach |= {i for i,j in h if j in {mate[a] for a in reach}}
                        assert not set(right).isdisjoint({mate[a] for a in reach})
    return count,nonclosest


def projections(rng):
    count = comparisons = 0
    for _ in range(70):
        v = set(range(8))
        a,b,x = {0,1,2},{3,4,5},{6,7}
        graph = {frozenset(e) for e in combinations(v,2) if rng.random()<.38}
        def clique(s):
            return all(frozenset(e) in graph for e in combinations(s,2))
        if any(clique(s) for s in combinations(v,4)):
            continue
        tri = [set(s) for s in combinations(v,3) if clique(s)]
        conflicts = tri+[set(e) for e in graph if not any(e<=t for t in tri)]
        def safe(s):
            return not any(e<=s for e in conflicts)
        c = max(len(s) for s in subsets(v) if safe(s))
        comparisons += bank(v,graph,conflicts,[s for s in subsets(v) if len(s)==c+1])[0]
        if not all(map(safe,(a,b,x))):
            continue
        choices = [[(u,w) for u,w in combinations(e,2)
                    if e&x <= {u,w} and (e&x or (u in a)!=(w in a))]
                   for e in conflicts]
        assert all(choices)
        for proj in product(*choices):
            count += 1
            for delete in (set(),{0},{6},{1,4}):
                pp = [edge for edge,e in zip(proj,conflicts) if not e&delete]
                jj = compress(a-delete,b-delete,x-delete,pp)
                for y in subsets(x-delete):
                    kept = (a|b|y)-delete
                    ok = consistent(y,jj)
                    assert ok==consistent(kept,[(u,w,1) for u,w in pp])
                    if ok:
                        assert len(kept)<=2*c
    assert count and comparisons
    return count,comparisons


def packing():
    # 100 disjoint pentagons with rank two each and D=0.
    # A further cycle has a marked closing edge with a third point.
    # Its rank is three, certified by alternating the path and its tip.
    a,b,x = set(),set(),set()
    edges = []
    for i in range(101):
        u = 6*i
        a.update([u,u+2])
        b.update([u+1,u+3])
        x.add(u+4)
        for j in range(5):
            p,q = u+j,u+(j+1)%5
            edges.append((p,q,{p,q}))
    b.add(605)
    edges[-1][2].add(605)
    c,h,r = 203,7,2
    d = 2*c-len(a|b)
    assert (len(x)-h)**r > (d+2*h)**(r+1)
    used = set()
    # The first round sets aside the tip but retains the edge. Later
    # rounds must remove its entire source, not just projected ends.
    for i in (100,0,1):
        tmp = {605} if i==100 else set()
        kept = (a|b|x)-used-tmp
        current = [(p,q,s) for p,q,s in edges if p in kept and q in kept and not s&used]
        j = compress(a&kept,b&kept,x&kept,[(p,q) for p,q,s in current])
        root = i*6+4
        assert not consistent({root},j)
        cycle = [(p,q,s) for p,q,s in current if p//6==i]
        support = set.union(*(s for p,q,s in cycle))
        assert len(cycle)==5 and not support&used and tmp<=support
        assert (support&x)=={root}
        used |= support


if __name__=="__main__":
    gen = Random(151)
    # A disjoint edge lets two pentagon witnesses make opposite choices.
    edges = {frozenset((i,(i+1)%5)) for i in range(5)} | {frozenset((5,6))}
    assert bank(set(range(7)),edges,edges,list(map(set,combinations(range(7),4))))[1]>0
    signed_checks(gen)
    packing()
    print("Signed graphs, temporary tip, disjoint packing and (projections, bank comparisons) passed:",projections(gen))
