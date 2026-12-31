"""Small constructive checks of both charges in RecoveryLayers.md."""
from itertools import combinations
from cut_rewiring import edge, powers, safe, conflicts
from grouped_requests import template


def test(v,g,roots,expected,layers,bad=False):
    original = safe(v,g)
    cap = max(map(len,original))
    loss = {a:cap-max(len(t) for t in original if a<=t) for a in powers(roots)}
    assert all(loss[a]==expected(a) for a in loss)
    graph,labels,_ = template(len(roots))
    lab = dict(zip(sorted(labels),sorted(roots)))
    non = set().union(*graph)-labels
    p = {i:-1-i for i in non}
    req = {p[i]:{lab[j] for j in lab if edge(i,j) in graph} for i in non}
    pe = {edge(p[i],p[j]) for i,j in graph if i in non and j in non}
    qe = set()
    q = set()
    for eg,requests in layers:
        ix = {i:-100-len(q)-i for i in range(len(requests))}
        q.update(ix.values())
        qe.update(edge(ix[i],ix[j]) for i,j in eg)
        req.update({ix[i]:r for i,r in enumerate(requests)})
    a = set(p.values())
    exterior = v-roots
    rows = {z:{u for u in exterior if any(edge(u,i) in g for i in r)}
            for z,r in req.items()}
    assert all(not rows[i]&rows[j] for i,j in pe|qe)
    out = {f for f in g if f<=exterior}|pe|qe
    out.update(edge(z,u) for z in rows for u in rows[z])
    universe = exterior|a|q
    assert not any(all(edge(i,j) in out for i,j in combinations(f,2))
                   for f in combinations(universe,4))
    forbidden = conflicts(universe,out)
    assert all(e in forbidden for e in pe|qe)
    pu,qu = safe(a,pe),safe(q,qe)
    demand = lambda s:frozenset().union(*(req[i] for i in s))
    assert all(len(s)<=len(demand(s)) for s in pu)
    assert all(len(s)<=loss[demand(s)] for s in qu)!=bad
    # Compute the rank of the physical output by factoring over the two
    # nonadjacent site graphs. Evaluate actual triangles and bare contacts.
    old_bad = [f for f in forbidden if f<=exterior]
    triggers = {z:[f-{z} for f in forbidden if z in f and len(f&set(req))==1]
                for z in req}
    best = 0
    for t in powers(exterior):
        if any(f<=t for f in old_bad):
            continue
        allowed = {z for z in req if not any(f<=t for f in triggers[z])}
        u = max((s for s in pu if s<=allowed),key=len)
        w = max((s for s in qu if s<=allowed),key=len)
        assert t|demand(u|w) in original
        best = max(best,len(t)+len(u)+len(w))
    assert best==cap+int(bad)
    return cap,best,len(universe)-len(v)


def shared():
    # Three independent roots, three leaves each and four common points.
    v = set(range(16))
    g = {edge(i,3+3*i+j) for i in range(3) for j in range(3)}
    g |= {edge(i,j) for i in range(12,16) for j in range(3,12)}
    eg,_,_ = template(2)
    layers = [(eg,[{0},{1},{0},{1},{2}])]
    args = v,g,set(range(3)),lambda a:2 if a else 0
    return test(*args,layers),test(*args,layers+[(set(),[{0}])],True)


def marked():
    # Disjoint cones over matchings. The link edges lose their only old
    # tips when the roots are removed, and are supported by the new sites.
    v = set(range(12))
    g = {edge(j,j+1) for j in range(2,12,2)}
    g |= {edge(int(i>=8),i) for i in range(2,12)}
    return test(v,g,{0,1},lambda a:sum(2-i for i in a),
                [({edge(0,1)},[{0},{1}]),(set(),[{0}])])


if __name__=="__main__":
    print("old rank, output rank, gain for shared and excessive",shared())
    print("two levels with marked contacts",marked())
