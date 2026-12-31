"""Deterministic local tests for SafeNeighbourhood.md."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, conflicts, powers, safe
from grouped_requests import template

rng = Random(151)


def free4(v, edges):
    return not any(all(edge(*p) in edges for p in combinations(t,2))
                   for t in combinations(v,4))


def check(v, edges, pool):
    assert free4(v, edges)
    safe0 = set(safe(v,edges))
    cap = max(map(len,safe0))
    bad = conflicts(v,edges)
    bare = edges & bad
    rows = {i:{x for x in v if edge(i,x) in edges} for i in pool}
    union = set().union(*rows.values())
    assert union.isdisjoint(pool)
    sets = powers(union)
    def obligations(group):
        u = set().union(*(rows[i] for i in group))
        pins = {x for x in u if any(edge(i,x) in bare for i in group)}
        shared = {x for x in u if sum(x in rows[i] for i in group)>1}
        return ({frozenset([x]) for x in shared} | {t for t in bad if t<=u}
                | {e for e in edges if e<=u and e & pins})

    def hits(req, z):
        return all(z & r for r in req)

    req = obligations(pool)
    clean = [x for x in sets if hits(req,x)]
    assert all(union-x in safe0 and sum(len(r-x) for r in rows.values())<=cap
               for x in clean)
    ret = {i:{t-{i} for t in bad if i in t} for i in pool}
    costs = {(x,i): min(len(z) for z in powers(rows[i]-x) if hits(ret[i],z|x))
             for i in pool for x in clean}
    for x in clean:
        price = sorted(costs[x,i] for i in pool)
        for a in range(1,len(pool)+1):
            assert sum(price[:a]) <= a*cap//len(pool)

    if len(pool)==4:
        pairs = [(0,1),(2,3)]
        path_list = set()
        group_list = set()
        for i,j in pairs:
            u = rows[i] | rows[j]
            path_list.update(frozenset([x]) for x in rows[i] & rows[j])
            path_list.update(t for t in bad if len(t)==3 and t<=u)
            path_list.update(edge(x,y) for x in rows[i] for y in rows[j]
                             if edge(x,y) in edges and {edge(i,x),edge(x,y),edge(y,j)} & bare)
            group_list.update(obligations({i,j}))
        assert all(hits(path_list,z)==hits(group_list,z) for z in sets)
        z = next(z for z in sets if hits(group_list,z))
        old = v-pool-z
        f = {e for e in edges if e<=old}
        w = set(old)
        # Pentagon minus two nonadjacent labels leaves a site edge and an isolate.
        for k,(i,j) in enumerate(pairs):
            x,y,t = range(100+3*k,103+3*k)
            w.update([x,y,t])
            f.add(edge(x,y))
            for label,site in [(i,x),(j,y)]:
                for u in rows[label]-z:
                    f.update([edge(site,u),edge(t,u)])
        assert free4(w,f) and len(w)==len(v)-len(z)+2
        assert max(map(len,safe(w,f)))<=cap

    count = restored = 0
    for a in powers(pool)[1:]:
        b = pool-a
        extra = set().union(*(ret[i] for i in a))
        assert min(len(x)+sum(costs[x,i] for i in a) for x in clean) == min(
            len(z) for z in sets if hits(req | extra,z))
        relaxed = obligations(b) | extra
        eligible = [z for z in sets if hits(relaxed,z)]
        for z in {eligible[0],rng.choice(eligible)}:
            old = v-pool-z
            q,l,_ = template(len(b))
            sites = set(range((0,2,5,8)[len(b)]))-l
            labels = dict(zip(sorted(l),sorted(b)))
            near = {j:{labels[i] for i in l if edge(i,j) in q} for j in sites}
            new = {j:j+100 for j in sites}
            f = {e for e in edges if e<=old}
            stripped = conflicts(old,f) & f
            f.update(edge(new[i],new[j]) for i,j in combinations(sites,2) if edge(i,j) in q)
            f.update(edge(new[j],x) for j in sites for i in near[j] for x in rows[i]-z)
            w = old | set(new.values())
            assert free4(w,f)
            restored += bool(stripped-conflicts(w,f))
            for selection in safe(w,f):
                chosen = [j for j in sites if new[j] in selection]
                decoded = set().union(*(near[j] for j in chosen))
                assert len(decoded)>=len(chosen)
                assert (selection & old) | a | decoded in safe0
                assert len(selection)<=cap-len(a)
            count += 1
    return count,restored


def main():
    # Original tips 0 and 1 are replaced, and a cross-row marked edge has tip 7.
    v = set(range(8))
    pool = set(range(3))
    edges = {edge(i,j) for i,j in [(0,3),(0,4),(3,4),(1,5),(1,6),(5,6),
                                     (4,5),(4,7),(5,7)]}
    count, restored = check(v,edges,pool)
    assert restored
    for _ in range(50):
        v = set(range(9))
        pool = set(range(4))
        pairs = list(combinations(v,2))
        rng.shuffle(pairs)
        edges = set()
        for i,j in pairs:
            e = edge(i,j)
            if not e<=pool and rng.random()<0.42 and free4(v,edges|{e}):
                edges.add(e)
        n,r = check(v,edges,pool)
        count += n
        restored += r
    # Component arithmetic of the family uses the base cycle only.
    base = set(range(5))
    cycle = {edge(i,(i+1)%5) for i in base}
    alpha = max(map(len,safe(base,cycle)))
    assert alpha==2
    for p in range(2,40):
        assert max(5*p,3*p+p*alpha)==5*p and p*(5-alpha)==3*p
        assert all(j*(j+3)//2 < (p+1)*j for j in range(1,p+1))
    print(count, "outputs checked,", restored, "with restored triangle support")


if __name__ == "__main__":
    main()
