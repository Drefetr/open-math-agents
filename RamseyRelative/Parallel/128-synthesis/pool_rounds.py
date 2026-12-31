"""Small local checks of PoolRounds.md. No Ramsey-order census."""
from fractions import Fraction
from random import Random
from itertools import combinations, product
import networkx as nx
from cut_rewiring import conflicts, edge, safe, rank, powers


def one_round(v,g,active,b,d,certified):
    cap = rank(v,g)
    bad = conflicts(v,g)
    spent = set()
    rows = {x:[] for x in active}
    while True:
        w = v-active-spent
        h = {e for e in g if e <= w}
        choices = [t for t in safe(w,h) if len(t) >= cap-d+1] if certified else [w]
        possible = []
        for e in bad:
            if len(e & active)!=1 or not e-active <= w:
                continue
            i, = e & active
            ends = e-active
            if len(rows[i])==b or not any(ends <= t for t in choices):
                continue
            if len(ends)==1:
                possible.append((i,ends))
            else:
                for z in w-ends:
                    if all(edge(z,x) in h for x in ends):
                        assert edge(i,z) not in g
                        possible.append((i,ends | {z}))
        if not possible:
            break
        i,f = min(possible,key=lambda p:(p[0],len(p[1]),sorted(p[1])))
        assert not spent & f
        rows[i].append(f)
        spent.update(f)
    unfinished = {x for x in rows if len(rows[x])<b}
    r = len(unfinished)
    if r:
        assert rank(w,h) <= cap-min(r,d)
        assert all(not any(e <= t | unfinished for e in bad)
                   for t in safe(w,h) if len(t)>=cap-min(r,d)+1)
        if not certified:
            assert all(not any(e <= t | unfinished for e in bad) for t in safe(w,h))
        assert len(active)+len(spent) <= (1+3*b)*len(active)-3*r
    return unfinished,rows


def ordered_control():
    v = set(range(11))
    g = {edge(3,4),edge(5,6)}
    for j in [1,2]:
        for x in (2*j+1,2*j+2):
            g.update([edge(j,x),edge(0,x),edge(j,x+4)])
    check_projection(v,g,{0,1,2})
    pending,first = one_round(v,g,{0,1,2},2,3,False)
    assert pending == {0} and not first[0]
    final,last = one_round(v,g,pending,2,1,False)
    assert not final and {f & {1,2} for f in last[0]} == {frozenset([1]),frozenset([2])}


def check_projection(v,g,p):
    # Compare all projections to direct physical return tests on the control.
    bad = conflicts(v,g)
    occ = []
    for i in p:
        for e in bad:
            if i not in e:
                continue
            f = e-{i}
            if len(f)==1:
                occ.append([(i,next(iter(f)))])
            else:
                for z in v-e:
                    if all(edge(z,x) in g for x in f):
                        occ.append([(i,x) for x in f | {z}])
    direct = {}
    for a in powers(p):
        costs = []
        for y in sorted(powers(v-a),key=len):
            w = v-a-y
            if all(not any(e <= a | t for e in bad)
                   for t in safe(w,{e for e in g if e <= w})):
                costs.append(len(y))
                break
        direct[a] = min(costs)
    best = {a:len(v) for a in direct}
    for w in ({i:4 for i in p},{i:i for i in p}):
        flows = []
        for arcs in product(*occ):
            graph = nx.DiGraph()
            for i in v:
                graph.add_edge(('in',i),('out',i),capacity=1)
                if i in p:
                    graph.add_edge('s',('out',i),capacity=w[i])
                else:
                    graph.add_edge(('out',i),'t')
            for i,j in arcs:
                graph.add_edge(('out',i),('in',j))
            values = []
            for a in direct:
                price = len({j for i,j in arcs if i in a}-a)
                best[a] = min(best[a],price)
                values.append(price+sum(w[i] for i in p-a))
            flows.append(nx.maximum_flow_value(graph,'s','t'))
            assert flows[-1] == min(values)
        assert min(flows)==min(direct[a]+sum(w[i] for i in p-a) for a in direct)
        assert best == direct


def thinning():
    # Two rounds with repeated exterior resources and distinct owners.
    # For each subfamily a cover needs at least the largest round demand.
    b = 20
    per = 2
    lists = {}
    for i in range(4):
        lists[i] = [frozenset([3*j+k for k in range(3)])
                    for j in range((i%2)*b,(i%2+1)*b)]
    assert 2*Fraction(per,b) <= Fraction(1,5)
    for labels in powers(range(4))[1:]:
        sizes = [len(labels & pair) for pair in ({0,1},{2,3})]
        for pair in ({0,1},{2,3}):
            resources = [f for i in labels & pair for f in lists[i]]
            assert len(set().union(*resources)) == 3*len(resources)
        assert b*max(sizes) >= 5*per*len(labels)
    chosen = [f for i in lists for f in lists[i][(i//2)*per:(i//2+1)*per]]
    assert len(chosen)==8 and len(set().union(*chosen))==24


if __name__ == '__main__':
    ordered_control()
    thinning()
    rng = Random(151)
    counts = [0,0]
    for _ in range(24):
        v = set(range(9))
        # A tripartite host, with an independent first class.
        g = {edge(i,j) for i,j in combinations(v,2) if i//3!=j//3 and rng.random()<.6}
        for certified in [True,False]:
            for b in [1,2]:
                for d in [1,2,3]:
                    u,_ = one_round(v,g,{0,1,2},b,d,certified)
                    counts[bool(u)] += 1
    assert min(counts)>0
    print('Ordered control, projected flows and thinning passed. Finished, stalled rounds:',counts)
