"""Tests of TipCharges.md. Run with assertions and NetworkX installed."""
from fractions import Fraction
from random import Random
import networkx as nx
from cut_rewiring import edge, conflicts, powers, rank


def closure(lists, rate, greatest=False):
    # lists maps each exterior edge to all surviving tips.
    universe = set().union(*lists.values())
    a,b = rate.numerator,rate.denominator
    scale = len(universe)+1
    graph = nx.DiGraph()
    graph.add_nodes_from(['s','t'])
    for z in universe:
        graph.add_edge(('tip',z),'t',capacity=a*scale+(-1 if greatest else 1))
    for e,tips in lists.items():
        graph.add_edge('s',('edge',e),capacity=b*scale)
        for z in tips:
            graph.add_edge(('edge',e),('tip',z),capacity=b*scale*len(lists)+1)
    _,(left,_) = nx.minimum_cut(graph,'s','t')
    return {z for z in universe if ('tip',z) in left}


def test_cut(lists,rate):
    v = set().union(*lists,*lists.values())
    subsets = powers(v)
    killed = {d:{e for e,t in lists.items() if t <= d} for d in subsets}
    cost = lambda d: len(killed[d])-rate*len(d)
    value = max(map(cost,subsets))
    core = frozenset(closure(lists,rate))
    assert core == frozenset.intersection(*(d for d in subsets if cost(d)==value))
    assert closure(lists,rate,True) == set().union(*(d for d in subsets if cost(d)==value))
    def fits(d, edges):
        active = [e for e in edges if not e & d and not lists[e] <= d]
        return all(len(a) <= rate * len(set().union(*(lists[e]-d for e in a)))
                   for a in powers(active))
    for d in subsets:
        if all(cost(d|z) <= cost(d) for z in subsets):
            assert core <= d
        if fits(d,lists):
            hit = {e for e in killed[core]-killed[d] if e & d}
            assert len(hit) >= cost(core)-cost(d & core)
        if d <= core:
            assert fits(d,lists) == fits(d,killed[core])


def test_burn(lists,rate):
    # Take minimal dense tip sets successively on one matching.
    remaining = dict(lists)
    spent, paid = set(), set()
    while remaining:
        dense = []
        for z in powers(set().union(*remaining.values()))[1:]:
            f = {e for e,t in remaining.items() if t <= z}
            if len(f) >= rate*len(z):
                dense.append((z,f))
        if not dense:
            break
        z,f = min(dense,key=lambda x:len(x[0]))
        assert not paid & f and not spent & z
        for u in powers(z)[1:]:
            count = sum(bool(remaining[e] & u) for e in f)
            assert count >= rate*len(u) and (z==u or count > rate*len(u))
        spent.update(z)
        paid.update(f)
        assert all(lists[e] <= spent for e in paid)
        assert len(paid) >= rate*len(spent)
        remaining = {e:t-z for e,t in remaining.items() if e not in f}
    # Each edge in this test has its own label and two private ends.
    region = set().union(*lists.values())
    while region:
        q = closure({e:t for e,t in lists.items() if t <= region},rate,True)
        assert spent <= q
        new = {z for z in q if sum(z in t and t <= q for t in lists.values()) >= rate}
        assert spent <= new
        if region == new:
            break
        region = new
    if rate == 1:
        return
    # The surviving lists have a matching covering at least 1/rate.
    left = set(remaining)
    graph = nx.Graph()
    graph.add_nodes_from(left)
    graph.add_edges_from((e,z) for e,ts in remaining.items() for z in ts)
    matching = nx.bipartite.maximum_matching(graph,top_nodes=left)
    assert rate*len(matching) >= 2*len(left)


def example(n):
    p = set(range(n))
    ends = {(i,j) for i in p for j in (0,1)}
    top = ends | {'w'}
    g = {edge('z','w')}
    for i in p:
        x,y = (i,0),(i,1)
        g.add(edge(x,y))
        g.update(edge(u,v) for u in (x,y) for v in (i,'z'))
    assert rank(top | p | {'z'},g)==len(top)
    h = {e for e in g if not e & p}
    assert all(not e <= top for e in conflicts(top | {'z'},h))
    bare = {e for e in h if 'z' not in e}
    assert rank(top,bare) == len(top)-n
    assert closure({e:{'z'} for e in bare},Fraction(1)) == {'z'}


if __name__ == '__main__':
    for n in (2,3,4):
        example(n)
    rng = Random(151)
    for i in range(36):
        rate = [Fraction(1),Fraction(3,2),Fraction(2)][i%3]
        # Abstract tip lists test the cut even with endpoint overlap.
        v = list(range(6))
        lists = {}
        for _ in range(6):
            x,y,z = rng.sample(v,3)
            lists.setdefault(edge(x,y),set()).add(z)
        test_cut(lists,rate)
        disjoint = {edge(2*j,2*j+1):set(rng.sample(range(20,25),rng.randint(1,3)))
                    for j in range(8)}
        test_burn(disjoint,rate)
    print('Shared-tip controls, 36 minimum cuts and 36 deletion processes passed.')
