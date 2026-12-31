"""Checks for PackedPrices.md. Assertions must be enabled."""
from itertools import product
from math import ceil
from cut_rewiring import edge, safe, conflicts, powers
from depth_splitting import f
from conditional_copies import test as copied_rank


def jumps():
    # Fixed base endpoints 6..11, isolated seed 12.
    i = set(range(6))
    base = set(range(6,12))
    x = {12}
    edges = {edge(j,j+6) for j in i} | {edge(j,j+1) for j in (0,2,4)}
    v = i|base|x
    choices = safe(v,edges)
    c = max(map(len,choices))
    t = lambda s:c-len(s-x)
    a = t(base|x)
    assert a==1 and max(len(s&i) for s in choices)==3
    tau = []
    for l in (0,1,3):
        lists = [s&i for s in choices if x<=s and t(s)<f(min(l,len(s&i)),a)]
        tau.append(min(len(z) for z in powers(i) if all(z&p for p in lists)))
    assert tau == [0,6,6]
    for z in powers(i):
        if len(z)<=1:
            assert any(x<=s and not z&s and len(s&i)==1 and t(s)<f(1,a)
                       for s in choices)
    # The low-cover case uses slack above the intrinsic rank.
    v = set(range(5))
    edges = {edge(j,(j+1)%5) for j in v}
    choices = safe(v,edges)
    assert all(5-len(s)>=f(len(s),3) for s in choices)
    assert copied_rank(v,edges,set(),set(),set(),{0:1})<=5


def mixing():
    # Two lists {0,2} and {1}. Base 3 is omitted twice, base 4 once.
    # The seed 5 activates pair 1,2. Check conflicts on actual vertices.
    e = {0,1,2}
    b = {3,4}
    seed = {5}
    edges = {edge(0,1),edge(0,3),edge(1,3),edge(2,3),edge(0,4),
             edge(1,5),edge(2,5),edge(1,2)}
    bad = conflicts(e|b|seed,edges)
    assert edge(0,4) in bad and frozenset((0,1,3)) in bad
    assert frozenset((1,2,5)) in bad
    ok = lambda s:all(not z<=s|seed for z in bad)
    assert ok(b) and ok({0,2}) and ok({1,4})
    missing = {3:2,4:1}
    marked = {0,1}
    def cost(s):
        return 2*len(s)+3*len(s&marked)
    # Project separately per bin. Compute all possible base demands.
    def demands(s):
        out = {frozenset()}
        for z in bad:
            if not z&b:
                if z<=s|seed:
                    return set()
                continue
            opts = {frozenset({y}) if x in s else frozenset()
                    for x in z&e for y in z&b}
            out = {a|w for a in out for w in opts}
        return out
    tested = 0
    bins = range(3)
    placements = [p for p in product(powers(b),repeat=3)
                  if all(sum(y in s for s in p)<=3-missing[y] for y in b)]
    for labels in product(bins,repeat=3):
        exact, projected = 99,99
        for dropped in powers(e):
            groups = [{x for x in e-dropped if labels[x]==j} for j in bins]
            for copies in placements:
                if all(ok(g|s) for g,s in zip(groups,copies)):
                    exact = min(exact,cost(dropped)+2*(3-sum(map(len,copies))))
            for demand in product(*(demands(g) for g in groups)):
                extra = sum(max(0,sum(y in d for d in demand)-missing[y])
                            for y in b)
                projected = min(projected,cost(dropped)+2*extra)
        assert exact==projected
        tested += 1
    return tested


def tree():
    graph = {edge(x,y) for x in range(3) for y in (3,x+4)}
    choices = safe(set(range(7)),graph)
    base = {3,4,5,6}
    sources = [{0,1,6},{2,4,5},base]
    bins = [{0,2,5},{1,4,6},base]
    assert max(map(len,choices))==4
    assert all(s in choices for s in sources+bins)
    assert sorted(x for s in sources for x in s)==sorted(x for s in bins for x in s)


def modules():
    for a in (10,31,100):
        b = 3*a//5
        for s in (4*a,a*a):
            t = ceil(f(s-1,a))
            assert t<f(s,a)
            # All maximal choices of a shore in each of the four pieces.
            for u,v,w,z in product((0,1),repeat=4):
                hits = [b*u+(s-b)*v,b*w+(s-b)*z]
                depth = a+(v+z)*(t-a)
                assert all(f(min(h,s-1),a)<=depth for h in hits)
                if u and w and not v and not z:
                    assert sum(hits)<s and depth<f(sum(hits),a)


if __name__=="__main__":
    jumps()
    tree()
    modules()
    print("Transversal jumps, copies, separate vs pooled prices, mixed assignments:",mixing())
