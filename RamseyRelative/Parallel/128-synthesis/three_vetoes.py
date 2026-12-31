"""Small controls for ThreeVetoes.md. Only witness-conditioned conclusions
are tested on below-order graphs, which need not supply every witness."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts, safe, rank, powers
from boundary_forests import matching


def neighbours(e,x):
    return set().union(*(a-{x} for a in e if x in a))


def board():
    # u, v, z, two surviving tips a,b and their private leaves
    return {edge(i,j) for i,j in [(0,1),(0,2),(1,2),(0,3),(2,3),
                                  (1,4),(2,4),(3,5),(4,6)]}


def witnesses(n, g, lists):
    v = set(range(n))
    h = g-{edge(0,1)}
    z = neighbours(h,0)&neighbours(h,1)
    a = [{0},{1},z]
    assert sum(map(len,lists+a)) == len(set().union(*lists,*a))
    assert all(not any(e<=s for e in h) for s in a+lists)
    new = {edge(x,y) for r,t in zip(lists,a) for x in r for y in t
           if edge(x,y) not in h and not neighbours(h,x)&neighbours(h,y)}
    out = h|new
    assert conflicts(v,out)==conflicts(v,h)|new
    assert not any(all(edge(*p) in g for p in combinations(t,2)) for t in combinations(v,4))
    k = rank(v,g)
    old = set(safe(v,g))
    found = []
    for w in safe(v,out):
        if len(w)<=k:
            continue
        assert len(w)==k+1 and {0,1}<=w and w&z
        assert w-{0} in old and w-{1} in old
        for r,t in zip(lists,a):
            for x,y in product(r&w,t&w):
                assert neighbours(h,x)&neighbours(h,y)
        found.append(w)
    return found


def pool():
    # 7 and 8 both stay in through the same outside point 9.
    # 10 is missing and matches to 11 on the selected side.
    g = board() | {edge(i,j) for i,j in [(7,9),(8,9),(9,2),(10,11),(11,3),(11,4)]}
    p = {7,8,10}
    h = g-{edge(0,1)}
    u = set().union(*(neighbours(h,i) for i in p))
    z = neighbours(h,0)&neighbours(h,1)
    reach = lambda x,y: neighbours(h,x)&neighbours(h,y)
    d = {x for x in u if reach(x,0) and reach(x,1)}
    r = {x for x in u-z if not reach(x,0)}
    choices = witnesses(12,g,[r,u-z-r,p])
    assert choices and d=={9,11}
    assert not matching([neighbours(h,i)&d for i in p])==len(p)
    for w in choices:
        assert w&p=={7,8}
        assert matching([neighbours(h,i)&d&w for i in p-w])==len(p-w)
        for tip in w&z:
            dz = d&neighbours(h,tip)
            for b in powers(p):
                ub = set().union(*(neighbours(h,i) for i in b))
                m = lambda x: len(neighbours(h,x)&b)
                lhs = len(d&w&ub)+sum(m(x) for x in dz-w)
                rhs = len(d&ub)+sum(m(x)-1 for x in dz&ub)
                assert len(b)<=lhs<=rhs
    return len(choices)


def colours():
    # Pivot 7 has a link edge 8-9. Only 8 reaches 0 in two steps.
    g = board() | {edge(i,j) for i,j in [(7,8),(7,9),(8,9),(8,3)]}
    h = g-{edge(0,1)}
    seen = []
    for a,b in product(range(3),repeat=2):
        if a==b:
            continue
        p,q,s = [{x for x,c in [(8,a),(9,b)] if c==j} for j in range(3)]
        ws = witnesses(10,g,[p,q,{7}])
        seen.append(len(ws))
        for w in ws:
            assert not w&({7}|q)
            assert any(edge(x,y) in g and neighbours(h,x)&neighbours(h,0)
                       for x,y in product(w&p,w&s))
    assert min(seen)==0 and max(seen)>0
    return seen


def deletion():
    # Two far labels with a shared bare neighbour. One selected maximum
    # supplies a matching to private contacts, even with the overlap.
    p = {7,8}
    g = board() | {edge(7,9),edge(8,9),edge(7,10),edge(8,11),edge(9,12)}
    x = {9,10,11}
    ws = witnesses(13,g,[set(),set(),p])
    assert ws
    for w in ws:
        assert matching([neighbours(g,i)&w&x for i in p])==len(p)
    # A marked blocker with one deleted endpoint and one white endpoint.
    g = board() | {edge(7,8),edge(7,9),edge(8,9)}
    ws = witnesses(10,g,[set(),set(),{7}])
    assert ws and all({8,9}<=w for w in ws)


if __name__=="__main__":
    deletion()
    print("pool witnesses",pool(),"colour witnesses",colours())
