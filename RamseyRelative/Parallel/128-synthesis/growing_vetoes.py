"""Local witness checks for GrowingVetoes.md. Run with assertions enabled."""
from itertools import permutations, product
from cut_rewiring import conflicts, edge, rank, safe
from three_vetoes import neighbours, board
from boundary_forests import matching


def triangles(i):
    return {edge(i,i+1), edge(i,i+2), edge(i+1,i+2)}


def available(h, guards, lists, x):
    n = neighbours(h,x)
    return {j for j,(a,r) in enumerate(zip(guards,lists))
            if not n&r and all(not n&neighbours(h,y) for y in a)}


def check(g, guards, lists):
    h = g-{edge(0,1)}
    v = set().union(*g)
    assert len(guards)==len(lists)
    assert sum(map(len,guards+lists))==len(set().union(*guards,*lists))
    assert all(not any(e<=s for e in h) for s in guards+lists)
    new = {edge(x,y) for a,r in zip(guards,lists) for x,y in product(a,r)
           if edge(x,y) not in h}
    assert conflicts(v,h|new)==conflicts(v,h)|new
    c = rank(v,g)
    ws = [w for w in safe(v,h|new) if len(w)>c]
    old = set(safe(v,g))
    for w in ws:
        assert len(w)==c+1 and w-{1} in old
        assert all(w&a for a in guards) and not any(w&r for r in lists)
    return ws


def growth():
    g = board() | triangles(7) | triangles(10)
    # The neighbourhoods share one ambient safe-set budget.
    pools = [neighbours(g,i) for i in (0,7,10)]
    union = frozenset().union(*pools)
    assert len(union)==sum(map(len,pools))
    assert union in safe(set(range(13)),g)
    a,r = [{0},{1},{2}],[set(),set(),set()]
    for i,j in [(7,0),(10,3)]:
        for x in (i,i+1,i+2):
            assert len(available(g-{edge(0,1)},a,r,x))==len(a)
        r[j].add(i)
        a.extend([{i+1},{i+2}])
        r.extend([set(),set()])
        ws = check(g,a,r)
        assert ws and all({i+1,i+2}<=w for w in ws)
    assert all({8,9,11,12}<=w for w in ws)
    # Giving 12 an old index leaves only one unrestricted class.
    r[4].add(12)
    assert not check(g,a[:5],r[:5])
    return len(ws)


def prices():
    # Two labels can remain via a shared short path, the third has
    # an actual selected blocker. Below order some permutations fail.
    g = board() | {edge(i,j) for i,j in [(7,9),(8,9),(9,2),(10,11),(11,3),(11,4)]}
    h = g-{edge(0,1)}
    a = [{0},{1},{2}]
    pool = {7,8,10}
    batches = [pool,{9},{11}]
    d = {x:available(h,a,[set()]*3,x) for x in set().union(*batches)}
    costs,counts = [],[]
    for p in permutations(range(3)):
        r = [set() for _ in a]
        for j,b in enumerate(batches):
            r[p[j]] = {x for x in b if p[j] in d[x]}
        bad = set(d)-set().union(*r)
        costs.append(len(bad))
        ws = check(g,a,r)
        counts.append(len(ws))
        for w in ws:
            t = w-{1}
            assert pool&t<=bad
            assert matching([neighbours(g,i)&bad&t for i in pool-t])==len(pool-t)
            assert len(bad)>=len(pool)
    assert max(counts)>0 and min(counts)==0
    assert sum(costs)==2*sum(3-len(z) for z in d.values())
    return costs,counts


if __name__=="__main__":
    # Four evaluations identify the polynomial difference (degree <= 3).
    charge = lambda t:t*(4*t*t+15*t+23)
    for t in range(1,5):
        assert charge(t)-charge(t-1)==6*(1+(2*t+2)*(2*t+1)//2)
    print("two-step witnesses",growth(),"costs and witness counts",prices())
