"""Local checks for ForcedShores.md. Only the standard library is used."""
from itertools import combinations

V = frozenset(range(12))
edges = {frozenset((i, j)) for i, row in enumerate([
    [1,5,7,8,11], [2,5,6,8], [3,6,8,9], [4,6,9,10], [5,6,10,11],
    [6,11], [], [8,9,10,11], [9], [10], [11], []]) for j in row}


def subsets(S, k):
    return [frozenset(t) for t in combinations(sorted(S), k)]


def independent(S):
    return not any(e <= S for e in edges)


def neighbours(x):
    return {y for y in V if {x,y} in edges}


def check():
    tri = [t for t in subsets(V,3) if all(e in edges for e in subsets(t,2))]
    assert len(edges)==30 and len(tri)==20
    assert all(sum(e <= t for t in tri)==2 for e in edges)
    assert not any(all(e in edges for e in subsets(q,2)) for q in subsets(V,4))
    for v in V:
        N=neighbours(v)
        assert len(N)==5 and all(len(neighbours(w)&N)==2 for w in N)
    assert {e for e in edges if e <= (neighbours(0)-{1})} == {
        frozenset(e) for e in [(8,7),(7,11),(11,5)]}
    tops=[t for t in subsets(V,6) if not any(q<=t for q in tri)]
    assert len(tops)==112 and all(any(q<=t for q in tri) for t in subsets(V,7))
    assert all(any([r for r in tri if r<=u]==[q] for u in subsets(V,7)) for q in tri)
    maximal=[s for k in range(13) for s in subsets(V,k)
             if independent(s) and all(not independent(s|{v}) for v in V-s)]
    assert len(maximal)==26
    assert all(any(t.isdisjoint(s|{v}) for t in tops) for s in maximal for v in V)
    rows={0:({2,5},{8,6}),5:({0,2},{8,6}),8:({0,6},{2,5})}
    for a,(r,s) in rows.items():
        assert r.isdisjoint(s)
        for row in (r,s):
            assert row.isdisjoint({a,1}) and independent(row)
            assert all(a in t or not t.isdisjoint(row|{1}) for t in tops)
    print(len(tops),'tops;',len(maximal)*len(V),'avoidance tests;',
          len(tri),'sharp triangles;',len(rows),'two-row tests')


if __name__=='__main__':
    check()
