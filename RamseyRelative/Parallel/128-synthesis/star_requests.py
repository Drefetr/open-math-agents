"""Local tests for StarRequests.md. No Ramsey number search."""
from itertools import combinations, product
from random import Random
from boundary_forests import matching
from cover_requests import independent, triangle_free
from cut_rewiring import conflicts, edge, powers

rng = Random(151)


def row(i, graph):
    return set().union(*(e-{i} for e in graph if i in e))


def gain_test():
    labels, points = set(range(5)), set(range(5,9))
    f = {edge(i,(i+1)%5) for i in labels}
    leaves = {0,2}
    centres = labels-leaves
    stars = {d:{d} | (row(d,f)&leaves) for d in centres}
    assert max(len(a) for a in powers(labels) if independent(a,f))==len(leaves)
    seen = set()
    for _ in range(50):
        h = {edge(i,x) for i in labels for x in points if rng.random()<0.35}
        h.update(edge(x,y) for x,y in combinations(points,2) if rng.random()<0.42)
        vertices = labels | points
        if any(all(edge(*e) in h for e in combinations(t,2))
               for t in combinations(vertices,4)):
            continue
        bad = conflicts(vertices,h)
        rows = {i:row(i,h) for i in labels}

        def union(d):
            return set().union(*(rows[i] for i in stars[d]))

        records = set()
        for e in f:
            i,j = e
            for x in rows[i]&rows[j]:
                records.add((e-leaves,frozenset([x])))
        for d in centres:
            for e in h | bad:
                if e <= union(d) and (e in bad or any(
                        edge(x,i) in bad for x in e for i in stars[d])):
                    records.add((frozenset([d]),e))

        best = 0
        for x,r in product(powers(points),powers(centres)):
            extra = {e for e in f if e<=leaves|r}
            disjoint = all(not ((rows[i]&rows[j])-x) for i,j in extra)
            legal = all(independent(union(d)-x,bad) and not any(
                edge(i,v) in bad and row(v,h)&(union(d)-x)
                for i in stars[d] for v in union(d)-x) for d in r)
            assert (legal and disjoint)==all(not a<=r or b&x for a,b in records)
            if legal and disjoint and len(r)-len(x)>best:
                best = len(r)-len(x)
                chosen = x,r,extra

        choices = [list(product(a,b)) for a,b in records]
        def value(projection):
            return matching([{v for u,v in projection if u==d} for d in centres])

        assert len(centres)-best == min(value(p) for p in product(*choices))
        seen.add(best)
        if best==0:
            continue
        x,r,extra = chosen
        sites = {d+10 for d in r}
        new = sites | (vertices-x)
        out = {e for e in h if not e&x} | extra
        out.update(edge(d+10,v) for d in r for v in union(d)-x)
        obad = conflicts(new,out)
        assert extra<=obad
        for s in powers(new):
            if independent(s,obad):
                old = s-sites
                active = {v-10 for v in s&sites}
                w = active&old
                assert matching([(stars[d]&leaves)-old for d in w])==len(w)
                assert independent(old | set().union(*(stars[d] for d in active)),bad)
    assert len(seen)>=3
    return sorted(seen)


def two_layers():
    leaves = set(range(3))
    y = {3+i:{i} for i in leaves}
    y.update({6+i:leaves-{i} for i in leaves})
    f = {edge(i,j) for i in y for j in y[i]}
    f |= {edge(3+i,6+i) for i in leaves} | {edge(3,4),edge(4,5)}
    q = {edge(3,5)}
    assert triangle_free(set(range(9)),f)
    for added in [q,set()]:
        hall = all(len(s)<=len(set().union(*(y[i] for i in s)))
                   for s in powers(y) if independent(s,f|added))
        alpha = max(len(s) for s in powers(range(9)) if independent(s,f|added))
        direct = all(matching([({d}|y[d])-t for d in s])==len(s)
                     for s in powers(y) if independent(s,added)
                     for t in powers(range(9)) if independent(t,f))
        assert hall == direct == (alpha==3) == bool(added)


def control():
    # One copy of each repeated obstruction. The proof handles repetitions.
    labels = set(range(8))
    f = {edge(i,(i+1)%8) for i in labels}|{edge(i,(i+4)%8) for i in labels}
    leaves = max((s for s in powers(labels) if independent(s,f)),key=len)
    centres = labels-leaves
    assert triangle_free(labels,f) and len(leaves)==3
    h = {edge(8,9)} | {edge(i,j) for i in leaves for j in (8,9)}
    n = 10
    for d,e in combinations(centres,2):
        x,y,z,w = range(n,n+4)
        h.update({edge(x,y),edge(x,z),edge(y,z),edge(d,x),edge(d,y),
                  edge(e,z),edge(e,w),edge(z,w)})
        n += 4
    for i in labels:
        for j in range(5):
            h.update({edge(n+j,n+(j+1)%5),edge(i,n+j),edge(n+5,n+j)})
        n += 6
    rows = {i:row(i,h) for i in labels}
    ns = {x:row(x,h) for x in range(n)}
    for x,y in h:
        tips = ns[x]&ns[y]
        assert tips and not any(ns[z]&tips for z in tips)
    for i,j in f:
        assert not rows[i]&rows[j]
    for s in powers(labels):
        u = set().union(*(rows[i] for i in s))
        ok = all(not (ns[x]&ns[y]&u) for x,y in h if {x,y}<=u)
        assert ok == (len(s&centres)<=1)
    assert all(len(set().union(*(row(i,f)&leaves for i in s)))>=len(s)
               for s in powers(centres) if independent(s,f))


if __name__ == "__main__":
    two_layers()
    control()
    print("matching and reconstruction checks passed, gains",gain_test())
