"""Local controls for TreeContacts.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations
import networkx as nx
from cut_rewiring import edge, powers
from boundary_forests import matching, partitions


def count_test(tree, terminals, joins):
    rows = [frozenset(e) for e in tree.edges]+[frozenset({x}) for x in terminals]
    links = {edge(frozenset({x}),e) for x,e in joins}
    rule = True
    for a,b in combinations(terminals,2):
        path = nx.shortest_path(tree,a,b)
        rule &= any((x,edge(u,v)) in joins for u,v in zip(path,path[1:]) for x in (a,b))
    counted = all(len(set().union(*s))>=len(s) for s in powers(rows)
                  if not any(e<=s for e in links))
    assert counted==rule
    return rule


def independence(g):
    # Exact independent-set recurrence on the two small triangle-free boards.
    @lru_cache(None)
    def size(v):
        if not v:
            return 0
        x = max(v,key=lambda u:len(v&g[u].keys()))
        return max(size(v-{x}),1+size(v-{x}-set(g[x])))
    return size(frozenset(g))


def hub(r):
    g = nx.Graph()
    h = 0
    a,u,c,b,d = [[1+i+j*r for i in range(r)] for j in range(5)]
    tree = nx.Graph()
    for i in range(r):
        tree.add_edges_from([(h,a[i]),(a[i],u[i])])
        g.add_edge(h,c[i])
        g.add_edges_from((x,y) for x in [a[i],u[i]] for y in [b[i],c[i],d[i]])
        g.add_edges_from((b[i],d[j]) for j in range(r) if j!=i)
    joins = {(u[i],edge(a[j],u[j])) for i,j in combinations(range(r),2)}
    assert count_test(tree,u,joins)
    for j in joins:
        assert not count_test(tree,u,joins-{j})
    out = g.subgraph(set(g)-set(tree)).copy()
    out.add_edges_from((frozenset({x}),e) for x,e in joins)
    for s in [frozenset(e) for e in tree.edges]+[frozenset({x}) for x in u]:
        out.add_edges_from((s,y) for x in s for y in g[x])
    for graph in [g,out]:
        assert not any(nx.triangles(graph).values())
    assert len(out)-len(g)==r-1
    assert independence(out)<=independence(g)
    # Compare with actual vertex-disjoint paths after each deletion.
    for deleted in powers(set(g)-set(tree)):
        rows = {x:set(g[x])-deleted for x in a+u}
        k = nx.Graph()
        k.add_nodes_from(rows)
        for x,y in combinations(rows,2):
            if not g.subgraph(rows[x]|rows[y]).number_of_edges():
                k.add_edge(x,y)
        pairs = nx.Graph()
        for comp in nx.connected_components(k):
            pairs.add_edges_from((x,y) for x,y in combinations(comp,2)
                                 if not rows[x]&rows[y])
        # Reachability alone can reuse intermediate labels. Test actual paths.
        sets = set()
        for x,y in pairs.edges:
            sets.update(frozenset(p) for p in nx.all_simple_paths(k,x,y))
        @lru_cache(None)
        def pack(v):
            return max([0]+[1+pack(v-p) for p in sets if p<=v])
        assert pack(frozenset(rows))<=len(deleted)
    return len(g),len(out),independence(g),independence(out)


def colours():
    # Four terminals, six lists. Check the projection-to-tree step
    # on a family with repeated points and on its one-colour deletions.
    vs = range(4)
    lists = {edge(x,y):{x,y} for x,y in combinations(vs,2)}
    for z in vs:
        rows = {e:s-{z} for e,s in lists.items()}
        assert all(len(set().union(*(r for e,r in rows.items() if e<=b)))>=len(b)-1
                   for b in powers(vs))
        assert any(nx.is_tree(nx.Graph([tuple(e) for e in t])) and
                   matching([rows[e] for e in t])==3 for t in combinations(rows,3))


def partition_test(tree):
    depth = nx.single_source_shortest_path_length(tree,0)
    parent = dict(nx.bfs_predecessors(tree,0))
    n = 0
    for blocks in partitions(list(tree)):
        rep = {v:min(part,key=lambda x:(depth[x],x)) for part in blocks for v in part}
        terms = sorted(set(rep.values()),key=lambda v:(depth[v],v))
        colour = {0:0}
        for v in terms[1:]:
            colour[v] = 1-colour[rep[parent[v]]]
        joins = nx.Graph()
        for u,v in combinations(terms,2):
            path = nx.shortest_path(tree,u,v)
            if colour[u]!=colour[v]:
                other = frozenset({v})
            else:
                other = edge(v,parent[v])
                assert other<=set(path) and u not in other
            assert all(rep[u]!=rep[x] for x in other)
            joins.add_edge(frozenset({u}),other)
        assert nx.is_bipartite(joins)
        n += 1
    return n


def joint_test():
    # Two trees can each be feasible alone but compete for the same point.
    groups = [[0,1,2],[3,4]]
    pairs = [edge(x,y) for g in groups for x,y in combinations(g,2)]
    def shortage(rows):
        rank = max(matching([rows[e] for e in t]) for t in powers(pairs)
                   if not t or nx.is_forest(nx.Graph([tuple(e) for e in t])))
        def deficit(parts):
            cross = [rows[e] for e in pairs if not any(e<=set(p) for p in parts)]
            return len(parts)-len(groups)-len(set().union(*cross))
        price = max(deficit(a+b) for a in partitions(groups[0])
                    for b in partitions(groups[1]))
        assert price==3-rank
        return price
    # Actual neighbourhoods of exterior points, including repeated colours across groups.
    contacts = [{0,1,3,4},{0,2},{1,2},{3,4},{0,1,2,3,4}]
    for kept in powers(range(len(contacts))):
        rows = {e:{i for i in kept if e<=contacts[i]} for e in pairs}
        gap = shortage(rows)
        if set(kept)=={0,1}:
            assert gap==1 and matching([rows[e] for e in pairs[:3]])==2 and rows[pairs[-1]]


if __name__=="__main__":
    joint_test()
    print("partitions",partition_test(nx.path_graph(6)),
          partition_test(nx.balanced_tree(2,2)))
    colours()
    print("orders and caps before and after",hub(2),hub(3))
