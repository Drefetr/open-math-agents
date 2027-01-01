"""Deterministic checks for CriticalCycles, using the standard library."""
from itertools import combinations, product
from random import Random


def subsets(v):
    return [frozenset(a) for k in range(len(v)+1) for a in combinations(v,k)]


def original(v, edges, conflicts, large):
    count = multiple = 0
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
            t = min(len(s-u) for s,u in pairs)
            assert t>0
            for s,u in pairs:
                if len(s-u)!=t:
                    continue
                l,r = s-u,u-s
                pl = [g&l for g in conflicts if g<=s]
                pr = [g&r for g in conflicts if g<=u]
                mixed = [list(product(g&l,g&r)) for g in conflicts
                         if g<=s|u and not g<=s and not g<=u]
                assert pl and pr and all(pl+pr+mixed)
                for left,right,h in product(product(*pl),product(*pr),product(*mixed)):
                    count += 1
                    multiple += max(len(set(left)),len(set(right)))>1
                    for side,roots,graph in [(l,left,h),(r,right,[(j,i) for i,j in h])]:
                        for a in subsets(side):
                            n = {j for i,j in graph if i in a}
                            assert len(n)>=len(a)+int(bool(a) and a.isdisjoint(roots))
                    for matching in product(*[{j for i,j in h if i==a} for a in l]):
                        if len(set(matching))!=t:
                            continue
                        mate = dict(zip(l,matching))
                        reach = set(left)
                        for _ in range(t):
                            reach |= {i for i,j in h if j in {mate[a] for a in reach}}
                        assert not set(right).isdisjoint({mate[a] for a in reach})
    return count,multiple


def check(v, edges, rng):
    sets = subsets(v)
    def clique(s):
        return all(frozenset(e) in edges for e in combinations(s,2))
    if any(clique(s) for s in combinations(v,4)):
        return (0,)*6
    tri = [s for s in sets if len(s)==3 and clique(s)]
    core = tri+[e for e in sorted(edges,key=sorted) if not any(e<=t for t in tri)]
    c = max(len(s) for s in sets if not any(e<=s for e in core))
    large = [s for s in sets if len(s)==c+1]
    raw = original(v,edges,core,large)
    rng.shuffle(core)
    for e in core[:]:
        if all(any(f<=s for f in core if f!=e) for s in large):
            core.remove(e)
    w = {e:[s for s in large if [f for f in core if f<=s]==[e]] for e in core}
    assert all(w.values())
    pairs = projections = diamonds = 0
    for e,f in combinations(core,2):
        if not e&f:
            continue
        pairs += 1
        diamonds += len(e&f)==2
        t = min(len(s-z) for s,z in product(w[e],w[f]))
        for s,z in product(w[e],w[f]):
            if len(s-z)!=t:
                continue
            l,r = s-z,z-s
            choices = [list(product(g&l,g&r)) for g in core if g not in (e,f) and g<=s|z]
            assert all(choices)
            for h in product(*choices):
                projections += 1
                for p,q in product(e&l,f&r):
                    for left,right,a,b,graph in [(l,r,p,q,h),(r,l,q,p,[(j,i) for i,j in h])]:
                        for u in subsets(left):
                            n = {j for i,j in graph if i in u}
                            assert len(n)>=len(u)
                            if u and a not in u:
                                assert len(n)>len(u) and len(n-{b})>=len(u)
                            if u and u!=left:
                                assert len(n|({b} if a in u else set()))>len(u)
                    if len(e&f)==2:
                        assert t>=2 and frozenset((p,q)) not in edges
    # Singleton price n-c, and also a randomly ordered partition into
    # blocks of size <=2. Its price is n minus min(n,2c,c+#doubletons).
    for block in (1,2):
        order = list(v)
        rng.shuffle(order)
        part = {x:i//block for i,x in enumerate(order)}
        price = max(0,len(v)-c-min(c,len(v)//2 if block==2 else 0))
        arcs = set()
        for g in core:
            options = [(i,j) for i,j in product(g,g) if part[i]<part[j]]
            if options:
                arcs.add(rng.choice(options))
        deg = [sum(i==x for i,j in arcs) for x in v]
        for h in range(1,len(v)+1):
            assert sum(d>=h for d in deg)>=price-(h-1)*c
        assert pairs>=sum(d*(d-1)//2 for d in deg)>=sum(
            j*max(0,price-j*c) for j in range(1,len(v)))
    return 1,pairs,projections,diamonds,*raw


def run():
    rng = Random(151)
    diamond = [frozenset(map(int,e)) for e in ('01','02','12','03','13','24','45','53')]
    control = check(range(6),set(diamond),rng)
    assert control[3]==1
    fork = {frozenset(e) for e in 'xy xp xq yp yq xz pb qc az ab ac'.split()}
    forced = check('xyzpqabc',fork,rng)
    assert forced[-1]>0
    data = [control,forced]
    for _ in range(180):
        v = range(rng.randrange(5,9))
        data.append(check(v,{frozenset(e) for e in combinations(v,2)
                             if rng.random()<0.42},rng))
    print('Graphs, incident pairs, projections, spine pairs, original projections, multiple roots:',*map(sum,zip(*data)))


if __name__=='__main__':
    run()
