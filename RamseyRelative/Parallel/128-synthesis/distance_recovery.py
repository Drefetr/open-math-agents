"""Local checks for DistanceRecovery.md, with no order search."""
from itertools import combinations
from math import inf
from cut_rewiring import edge, rank, safe
from three_vetoes import neighbours, board


def metric(v,g):
    d = {(i,j): (0 if i==j else 1 if edge(i,j) in g else inf)
         for i in v for j in v}
    for k in v:
        for i in v:
            for j in v:
                d[i,j] = min(d[i,j], d[i,k]+d[k,j])
    return d


def glue(v,g,x,y):
    d = metric(v,g)
    assert d[x,y]>=4
    z = max(v)+1
    out = g|{edge(x,y)}|{edge(z,t) for t in neighbours(g,x)|neighbours(g,y)}
    u = v|{z}
    after = metric(u,out)
    assert rank(u,out)<=rank(v,g)
    assert not any(all(edge(a,b) in out for a,b in combinations(s,2))
                   for s in combinations(u,4))
    for p,q in combinations(v-{x,y},2):
        if d[p,q]>=4:
            cost = min(d[p,x]+d[q,y],d[p,y]+d[q,x])
            assert (after[p,q]<=3)==(cost<=3)
    return u,out


def regression():
    v = set(range(5))
    g = {edge(0,1),edge(2,3),edge(3,4)}
    u,out = glue(v,g,0,2)
    assert metric(u,out)[1,4]==3
    bad = out|{edge(1,4),edge(6,0),edge(6,3)}
    assert frozenset({2,4,5,6}) in safe(v|{5,6},bad)
    assert rank(v,g)==3 and rank(v|{5,6},bad)==4


def marked():
    # 0 and 4 share neighbours. Their partners are in a different component.
    v = set(range(10))
    g = board()|{edge(7,8),edge(8,9)}
    assert neighbours(g,0)&neighbours(g,4)
    d = metric(v,g)
    trials = 0
    for p,q in combinations(v,2):
        if d[p,q]>=4:
            glue(v,g,p,q)
            trials += 1
    for first,second in [((0,7),(4,9)),((4,9),(0,7))]:
        u,out = glue(v,g,*first)
        final,result = glue(u,out,*second)
        assert len(final)==len(v)+2 and rank(final,result)<=rank(v,g)
    return trials


def shore():
    # Two distant first endpoints and three mutually adjacent partners.
    v = set(range(7))
    g = {edge(i,i+1) for i in range(3)} | {edge(*e) for e in combinations([4,5,6],2)}
    u,out = glue(v,g,0,4)
    d = metric(u,out)
    assert d[3,5]>=4 and d[3,6]>=4
    glue(u,out,3,5)


if __name__=="__main__":
    shore()
    regression()
    print("one-edge regression passed, marked host operations",marked())
