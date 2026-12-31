"""Local tests of BipartiteVeto.md, without searching for first failures."""
from itertools import combinations
from random import Random
import networkx as nx
from cut_rewiring import conflicts, safe, edge, powers

rng = Random(151)


def graph(v, edges):
    g = nx.Graph()
    g.add_nodes_from(v)
    g.add_edges_from(tuple(e) for e in edges)
    return g


def marks(v, e):
    return e-conflicts(v,e)


def profile(v, e):
    m = marks(v,e)
    ns = {x:set().union(*(f-{x} for f in m if x in f)) for x in v}
    d = {x:len(ns[x]) for x in v}
    w = {x:sum(d[y] for y in ns[x]) for x in v}
    return len(m),ns,d,w,sum(k*k for k in d.values())


def clone(g, v, i, r, s):
    old = set(g)-{v}
    e = {edge(a,b) for a,b in g.edges if v not in (a,b)}
    out = e | {edge(v,x) for x in set(g[i])-{v}}
    out.update(edge(i,x) for x in r)
    out.update(edge(v,x) for x in s)
    assert max(map(len,nx.find_cliques(graph(set(g),out))))<4
    return old,e,out


def veto(g, v, i, r, s):
    old,e,out = clone(g,v,i,r,s)
    k = max(map(len,safe(old,e)))
    through = any(i in t and not t&(r|s) and len(t)==k for t in safe(old,e))
    actual = max(map(len,safe(set(g),out)))
    assert (actual>k)==through
    assert actual == max(len(t) + (i in t)*((not t&r)+(not t&s)-1)
                         for t in safe(old,e))
    h,_,dh,_,_ = profile(old,e)
    n,_,_,_,pot = profile(set(g),out)
    assert n==h+dh[i]
    m,p,d,w,base = profile(set(g),{edge(a,b) for a,b in g.edges})
    if d[v] and d[v]==d[i]==dh[i] and m-h==d[v]:
        assert pot-base==2*(w[i]-w[v])+len(p[i]^p[v])
        return 1
    return 0


def paid(g, v, i, near=False):
    verts = set(g)
    original = {edge(a,b) for a,b in g.edges}
    m,p,d,_,_ = profile(verts,original)
    common = set(g[i])&set(g[v])
    link = g.subgraph(p[v]-common)
    bare = set(g[v])-p[v]-common
    if near:
        assert not d[i]
        pinned = {x for x in link if set(g[x])&set(g[i])}
        left = set().union(*(set(link[x]) for x in pinned))
        right = set(link)-pinned-left
        assert not link.subgraph(left).number_of_edges()
        assert not any(set(g[x])&set(g[i]) for x in left|right|bare)
        bill = len(right)
    else:
        assert not any(g.has_edge(x,y) for x in g[i] for y in g[v])
        bill = len(link)+1
        for s in powers(set(link)):
            if link.subgraph(s).number_of_edges():
                continue
            rem = link.subgraph(set(link)-s)
            cost = 0
            row = set()
            for cc in nx.connected_components(rem):
                sub = rem.subgraph(cc)
                if nx.is_bipartite(sub):
                    row.update(x for x,c in nx.bipartite.color(sub).items() if c)
                else:
                    row.update(cc)
                    cost += len(cc)
            if cost<bill:
                bill,left,right = cost,set(s),row
    _,_,out = clone(g,v,i,left|bare,right)
    assert len(marks(verts,out))<=m-d[v]+d[i]+bill
    choices = set(safe(verts,original))
    for t in safe(verts,out):
        projected = t if v not in t or i in t else (t-{v})|{i}
        assert projected in choices
    return bill


def joint():
    # Three labels, a link edge, a bare contact and two adjacent veto vertices.
    verts = set(range(9))
    labels = {0,1,2}
    e = {edge(0,3),edge(0,4),edge(3,4),edge(1,5),edge(2,6),
         edge(7,8),edge(5,6)}
    tops = safe(verts,e)
    k = max(map(len,tops))
    for y in powers(verts):
        if len(y)>2:
            continue
        d = {i for i in labels if not any(t&labels=={i} and len(t)==k and
                                           not t&(y|{7,8}) for t in tops)}
        copies = {x+10 for x in d}
        out = e | {edge(x,7) for x in labels}
        for x in d:
            ns = set().union(*(a-{x} for a in e if x in a))
            out.update(edge(x+10,j) for j in ns|(labels-{x})|{8})
        assert max(map(len,safe((verts-y)|copies,{a for a in out if not a&y})))<=k


if __name__=="__main__":
    joint()
    veto(nx.empty_graph(4),0,1,{2},{3})
    # Distance two through a common bare neighbour. Both links are triangles' bases.
    example = graph(range(7),{edge(0,2),edge(1,2),edge(0,3),edge(0,4),
                             edge(3,4),edge(1,5),edge(1,6),edge(5,6)})
    assert paid(example,0,1)==0
    # A penultimate marked point forces its neighbours onto the first row.
    near = graph(range(8),{edge(0,x) for x in range(2,7)} |
                 {edge(2+j,2+(j+1)%5) for j in range(5)}|{edge(1,7),edge(7,2)})
    assert paid(near,0,1,True)<5
    # Actual positive residual bill on a four-chromatic triangle-free link.
    link = nx.mycielski_graph(4)
    cone = graph(range(13),{edge(x,y) for x,y in link.edges}|
                 {edge(11,x) for x in link.nodes})
    assert paid(cone,11,12)>0
    example.add_edges_from([(7,3),(7,4)])
    ties = veto(example,0,1,{3},{4})
    assert ties==1
    for _ in range(75):
        g = nx.empty_graph(8)
        for x,y in combinations(g,2):
            if rng.random()<0.29 and not g.subgraph(set(g[x])&set(g[y])).number_of_edges():
                g.add_edge(x,y)
        v,i = rng.sample(list(g),2)
        h = g.subgraph(set(g)-{v})
        remote = set(h)-set(nx.single_source_shortest_path_length(h,i,cutoff=2))
        r,s = set(),set()
        for x in sorted(remote):
            for part in (r,s):
                if not part & set(g[x]):
                    part.add(x)
                    break
        ties += veto(g,v,i,r,s)
    assert ties
    print("veto, tie potential, paid projection and joint omissions passed")
