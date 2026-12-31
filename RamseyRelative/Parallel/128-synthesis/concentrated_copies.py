"""Checks for ConcentratedCopies.md. Assertions must be enabled."""
from itertools import combinations
from math import comb
from cut_rewiring import edge, powers, safe, conflicts


def projection(vertices, graph, lost, sample, cap):
    rem = vertices-lost
    edges = {e for e in graph if e<=rem}
    out = {(i,j) for i in rem for j in range(1+int(i in sample))}
    links = {edge(a,b) for a,b in combinations(out,2)
             if edge(a[0],b[0]) in edges}
    projected = [s for s in safe(rem,edges) if len(s)+len(s&sample)>cap]
    actual = {frozenset(i for i,j in s) for s in safe(out,links) if len(s)>cap}
    assert actual == set(projected)
    return projected


def extension():
    # Every two-point sample loses initially, but one prefix deletion
    # strips the only tip. The use of intrinsic safety is essential.
    i = {0,1,2}
    v = i|{3}
    g = {edge(x,y) for x,y in combinations(i,2)}
    assert max(len(s&i) for s in safe(v,g))==2
    for x in i:
        sample = i-{x}
        assert projection(v,g,set(),sample,4)
        assert not projection(v,g,{x},sample,4)
        assert 2>len({x})
    # Check completion bound for a nontrivial family with slack in M.
    domain = set(range(8))
    usable = [s for s in powers(domain) if len(s)==3 and not {0,1}<=s]
    assert all(any(u<=set(s) for u in usable) for s in combinations(domain,4))
    h = max(combinations(domain,2),key=lambda h:sum(set(h)<=u for u in usable))
    rest = set.union(set(),*(set(u)-set(h) for u in usable if set(h)<=u))
    assert len(rest)*comb(4,3)>=len(domain)-len(h)


def tips():
    # Keep all costs exact. The private tips may be paid for outside S.
    n = 2
    x = 3*n
    sample = set(range(2*n))
    v = set(range(x+1))
    g = set()
    triples = []
    for j in range(n):
        a,b,y = 2*j,2*j+1,2*n+j
        triples.append({a,b,y})
        g.update([edge(a,b),edge(x,a),edge(x,b),edge(y,a),edge(y,b)])
    c = 2*n+3*n//2
    assert len(conflicts(v,g))==2*n
    for d in powers(v-{x}):
        if 1+len(d)+len(d&sample)>=len(sample):
            continue
        rows = projection(v,g,d|{x},sample,c)
        if not d:
            assert rows
        for u in rows:
            assert len(u&sample)>=3*n//2
            assert all(not (p&sample)<=u or (p-sample).isdisjoint(u|d)
                       for p in triples)
    assert not projection(v,g,v-sample,sample,c)
    # The scalable instance at cap floor(3.5n).
    for n in (10,41,200):
        cap = 2*n+3*n//2
        assert 4*(n-n//10)>cap
        assert 3*n//2-n >= (3*n//2-(n+1)+1)/2


def scales():
    # Use log exponents as rational numbers, without large binomials.
    from fractions import Fraction as F
    bill = F(9,8)
    sample = bill+F(1,200)
    assert F(4,3)-(sample-1)*F(115,88)>sample>bill
    assert 115+27>141 and 99*260-14100>11500


if __name__=="__main__":
    extension()
    tips()
    scales()
    print("Completion, unique tip, repeated supports and sample scaling passed.")
