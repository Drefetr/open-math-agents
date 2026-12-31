"""Local checks for TightBoundary.md, without assuming a first failure exists."""
from itertools import combinations
from random import Random
import networkx as nx
from cut_rewiring import conflicts, edge, powers, safe, rank


def induced(g,w):
    return {e for e in g if e <= w}


def independent(g,w):
    return not induced(g,w)


def test(a,z,w,g,classes):
    v = a|z|w
    bad = conflicts(v,g)
    bare = {e for e in bad if len(e)==2}
    tri = bad-bare
    neighbours = {u:{x for x in v if edge(u,x) in g and x!=u} for u in v}
    assert independent(g,a)
    if any(not independent(g,set.intersection(*(neighbours[u] for u in e))) for e in g):
        return None
    if any(any(e <= a|t for e in bad) for t in safe(w,induced(g,w))):
        return None
    union = [set().union(*(neighbours[u] for u in part)) for part in classes]
    for part,n in zip(classes,union):
        if any(t <= n for t in tri):
            return None
        if any(neighbours[x]&n for u in part for x in n if edge(u,x) in bare):
            return None
    def tips(e):
        return set.intersection(*(neighbours[u] for u in e))
    exc = {e for e in induced(g,w) if tips(e)&z and not tips(e)&a}
    free = {i for i in z if not any(edge(i,j) in bare for j in a)}
    rows = {i:{x for x in w if edge(i,x) in bare or (edge(i,x) in g and tips(edge(i,x))&a)}
            for i in free}
    lists = {}
    for i in free:
        lists[i] = induced(g,rows[i]) | {e|{t} for e in induced(g,w)
                                       if i in tips(e) for t in tips(e)&w}
        assert all(any(e <= f and i in tips(e) for e in exc) for f in lists[i])
    outputs = 0
    for u in powers(free)[1:]:
        if not independent(g,u):
            continue
        for x in powers(w):
            if any(not f&x for i in u for f in lists[i]):
                continue
            b = w-x
            h = induced(g,b) | {edge(i,j) for i in u for j in rows[i]-x}
            assert all(not any(e <= t|a for e in bad) for t in safe(b|u,h))
            outputs += 1
    links = 0
    if not exc and not free:
        for root in w:
            link = nx.Graph()
            link.add_nodes_from(neighbours[root])
            link.add_edges_from(map(tuple, induced(g,neighbours[root])))
            for comp in nx.connected_components(link):
                if comp <= w or len(comp)==1:
                    continue
                assert not induced(g,comp&w)
                assert nx.is_bipartite(link.subgraph(comp))
                links += 1
        for root in a|z:
            n = neighbours[root] & (a|z)
            small = nx.Graph()
            small.add_edges_from(map(tuple,induced(g,n)))
            assert nx.is_bipartite(small)
    return outputs,links,len(exc),sum(map(len,lists.values()))


def controls():
    # A redundant opposite chord in the eight-cycle with all opposite chords.
    w = set(range(8))
    h = {edge(x,(x+d)%8) for x in w for d in (1,4)}
    assert rank(w,h) == rank(w,h-{edge(0,4)}) == 3
    a,z = {8},{9}
    g = h | {edge(8,9),edge(9,0),edge(9,4)}
    assert rank(a|z|w,g)==4 and test(a,z,w,g,[a,set()])[2]==1
    # A nonempty outside link and a wholly internal link at the same point.
    a,z,w = {0,1},{2,3},{4,5,6,7}
    g = {edge(i,j) for i,j in [(0,4),(0,5),(4,5),(1,2),(1,3),
                                 (2,4),(2,5),(3,4),(0,3),(4,6),(4,7),(6,7)]}
    assert test(a,z,w,g,[{0},{1}])[1] > 0
    # Both a forced row pair and a shared internal tip, with two free sites.
    g = {edge(i,j) for i,j in [(0,2),(0,4),(1,2),(1,5),(2,4),(2,5),
                                 (4,5),(4,6),(5,6),(3,4),(3,5)]}
    out = test(a,z,w,g,[{0},{1}])
    assert out and out[0]>0 and out[3]>=3


if __name__=='__main__':
    controls()
    rng = Random(151)
    counts = [0]*5
    for _ in range(150):
        a,z,w = {0,1,2},{3,4},{5,6,7,8}
        g = {edge(i,j) for i,j in combinations(sorted(a|z|w),2)
             if not {i,j}<=a and rng.random()<.28}
        # Remove bare root-to-remainder edges to test universal returns.
        g -= {e for e in conflicts(a|z|w,g) if len(e)==2 and e&a and e&w}
        res = test(a,z,w,g,[{0,1},{2}])
        if res is not None:
            counts = [x+y for x,y in zip(counts,(1,)+res)]
    print('Controls passed. Random hosts, outputs, mixed links, exceptional edges, records:',counts)
