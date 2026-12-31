"""Local checks for CyclicRows.md, run with assertions enabled."""
from itertools import combinations, product
import networkx as nx


def board(n, extras):
    g = nx.Graph()
    req = {}
    for i,j in product(range(3),range(n)):
        req[i,j] = {i,3+j}
    for i in extras:
        req[i,-1] = set(range(3))-{i}
    g.add_nodes_from(req)
    for i in range(3):
        g.add_edges_from(((i,j),((i+1)%3,k)) for j,k in combinations(range(n),2))
    for i in extras:
        g.add_edges_from(((i,-1),(i,j)) for j in range(n))
    assert not any(nx.triangles(g).values())
    assert all(req[a].isdisjoint(req[b]) for a,b in g.edges)
    # All independent selections, including nonmaximal ones.
    count = 0
    for s in nx.enumerate_all_cliques(nx.complement(g)):
        assert len(s)<=len(set.union(*(req[v] for v in s)))
        count += 1
    return g,req,count


def control(n):
    # Three private matching edges for each same-side pair.
    labels = set(range(n+3))
    t = 2*n-4
    shared = {('s',i) for i in range(t)}
    g = nx.Graph()
    extra = {('extra',i) for i in range(t-len(labels))}
    g.add_edges_from(product(labels|extra,shared))
    leaves = set()
    for side in [range(3),range(3,n+3)]:
        for u,v in combinations(side,2):
            for d in range(3):
                x,y = (u,v,d),(v,u,d)
                g.add_edges_from([(u,x),(x,y),(y,v)])
                for z in [x,y]:
                    leaves.add(('leaf',z))
                    g.add_edge(z,('leaf',z))
    assert not any(nx.triangles(g).values())
    for a,b in combinations(labels,2):
        assert set(g[a]) & set(g[b]) == shared
        assert (g.subgraph(set(g[a])|set(g[b])).number_of_edges()==0)==((a<3)!=(b<3))
    h,req,_ = board(n,())
    out = g.subgraph(set(g)-labels-shared).copy()
    site = {x:('site',*x) for x in h}
    out.update(nx.relabel_nodes(h,site))
    out.add_edges_from((site[x],v) for x in h for u in req[x] for v in g[u] if v not in shared)
    assert not any(nx.triangles(out).values())
    assert len(out)==len(g)+1 and t>=len(labels)-1
    # A leaf and its parent pay one each pair, attained by all leaves.
    for q in [g,out]:
        assert all(q.degree[x]==1 for x in leaves)
        assert len({next(iter(q[x])) for x in leaves})==len(leaves)
    assert len(g)==len(labels|extra|shared)+2*len(leaves)
    assert not g.subgraph(labels|extra|leaves).number_of_edges()
    assert out.subgraph(extra|leaves|set(site.values())).number_of_edges()==h.number_of_edges()
    assert all(not set(out[x]) & set(site.values()) for x in extra|leaves)
    a = len(leaves)+max(len(labels|extra),t)
    b = len(leaves|extra)+max(map(len,nx.find_cliques(nx.complement(h))))
    assert b<=a
    return len(g),len(out),a,b


if __name__=='__main__':
    print('selections',sum(board(n,range(e))[2] for n in range(1,8) for e in range(4)))
    print('orders and caps',control(6),control(8))
