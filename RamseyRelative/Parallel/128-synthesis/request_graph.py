"""Exact local checks on sampling, compatible blocker lists and actual erasures."""
from fractions import Fraction as F
from itertools import combinations
from cut_rewiring import edge, powers, safe


def sampling():
    v = set(range(8))
    g = {edge(i,(i+1)%8) for i in v} | {edge(0,2),edge(3,5)}
    adj = lambda i:{j for j in v if edge(i,j) in g}
    blocks = {i:{(i+j)%11 for j in range(4)} for i in v}
    load = max(sum(a in b for b in blocks.values()) for a in range(11))
    for x,y in g:
        forced = {x,y}
        p = F(1,20)
        losses = degrees = common = mass = F(0)
        for extra in powers(v-forced):
            prob = p**len(extra)*(1-p)**(len(v)-2-len(extra))
            mass += prob
            losses += prob*sum(len(blocks[x]&blocks[z]) for z in extra)
            degrees += prob*len(adj(x)&(forced|extra))
            common += prob*bool(adj(x)&adj(y)&extra)
        assert mass==1 and losses<=len(blocks[x])*load*p
        assert degrees<=1+p*len(adj(x)) and common<=p*len(adj(x)&adj(y))


def internal():
    # Twice subdivide every edge of K5 except the requested edge 12.
    core = set(range(5))
    e = edge(1,2)
    g = {e}
    top = {0}
    w = {1,2}
    for i,j in combinations(core,2):
        if {i,j}==e:
            continue
        a,b = (i,j),(j,i)
        g.update([edge(i,a),edge(a,b),edge(b,j)])
        top.add(b if i==0 else a)
        w.add(b if i in (1,2) else a)
    # Endpoints of a subdivided edge selected together cost one internal slot.
    assert max(len(u)+9-sum({i,j}<=u and {i,j}!=e for i,j in combinations(core,2))
               for u in powers(core) if not e<=u)==len(top)==10
    assert not any(a<=top for a in g)
    assert len(w)==11 and not any(a<=w for a in g-{e})
    labels = {1,2}
    blocks = {x:{(x,0),(x,3)} for x in labels}
    assert not blocks[1]&blocks[2]
    for x in labels:
        assert blocks[x]<=top-w and all(edge(x,z) in g for z in blocks[x])
    records = [w-{y} for y in labels]
    assert sum(len(s-top-labels) for s in records)>=2+2*len(records)


def repeated():
    # Three odd cycles. For each swap direction one common maximum across copies
    # are tested by recomputing the local conflicts after each erasure.
    cycle = {edge(i,(i+1)%7) for i in range(7)}
    t = {0,2,4}
    x = 1
    assert max(map(len,safe(set(range(7)),cycle)))==len(t)
    local = {}
    for y in (0,2):
        local[y] = [s for s in safe(set(range(7)),cycle-{edge(x,y)}) if len(s)==4]
        assert len(local[y])==1
    copies = range(3)
    top = {(i,v) for i in copies for v in t}
    labels = {(i,x) for i in copies}
    g = {frozenset((i,v) for v in a) for i in copies for a in cycle}
    for y in local:
        s = {(i,v) for i in copies for v in local[y][0]-{y}}
        assert not any(a<=s for a in g)
        for i in copies:
            w = s|{(i,y)}
            assert len(w)==len(top)+1
            assert {a for a in g if a<=w}=={edge((i,x),(i,y))}
        assert len(s-top-labels)>=len(labels)
        maxima = set()
        for chosen in powers(set(copies)):
            alt = (s-{(i,x) for i in chosen})|{(i,y) for i in chosen}
            assert len(alt)==len(top) and not any(a<=alt for a in g)
            maxima.add(frozenset(alt))
        assert len(maxima)==2**len(copies)


if __name__=='__main__':
    sampling()
    internal()
    repeated()
    print('Conditional sampling, paired omissions and simultaneous exchanges passed.')
