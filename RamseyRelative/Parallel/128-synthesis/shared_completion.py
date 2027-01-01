"""SharedCompletion: finite algebra and independent checks of the separation."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from prescribed_completion import edge, ok
from seed_payment import conflicts, subsets


def sampling(rng):
    v = frozenset(range(6))
    f = {edge(i,j) for i,j in combinations(v,2) if rng.random()<.35}
    users = [frozenset(x for x in v if rng.random()<.6) for _ in range(3)]
    rows, probs = [], []
    for i,group in enumerate(users):
        pi = Q(i+1,4)
        free = [s for s in subsets(group) if ok(s,f)]
        parts = []
        todo = group
        while todo:
            part = max((s for s in free if s<=todo), key=len)
            parts.append(part)
            todo -= part
        if not parts:
            parts.append(frozenset())
        rows.append([(frozenset(),1-pi)]+[(a,pi/len(parts)) for a in parts])
        probs.append(pi/len(parts))
    need = {x:{i for i,g in enumerate(users) if x in g} for x in v}
    theta = {x:prod((probs[i] for i in need[x]),start=Q(1)) for x in v}
    mass = dict.fromkeys(v,Q(0))
    joint = dict.fromkeys(f,Q(0))
    gain = Q(0)
    for draw in product(*rows):
        p = prod(a[1] for a in draw)
        live = {x for x in v if all(x in draw[i][0] for i in need[x])}
        for x in live:
            mass[x] += p
        for e in f:
            if e<=live:
                joint[e] += p
        best = max((s for s in subsets(live) if ok(s,f)),key=len)
        gain += p*(len(best)-len(set().union(*(need[x] for x in best))))
    assert theta==mass
    for i,j in f:
        assert joint[edge(i,j)] == (0 if need[i]&need[j] else theta[i]*theta[j])
    assert gain >= len(v)**2/(sum(1/p for p in theta.values())+2*len(f))-Q(6,4)


def control(m):
    r,t = set(range(0,8,2)),set(range(1,8,2))
    es = {edge(i,i+1) for i in range(7)} | {edge(0,4),edge(3,7)}
    tips, leaves = [], []
    a = 8
    for i in range(7):
        for _ in range(1 if i%2 else 2):
            es.update([edge(i,a),edge(i+1,a)])
            if i%2:
                t.add(a)
                tips.append(a)
                es.add(edge(a,a+1))
                r.add(a+1)
                leaves.append(a+1)
                a += 2
            else:
                r.add(a)
                a += 1
    core = r|t
    assert (len(r),len(t))==(15,7)
    modules = []
    xn = set(range(8))
    u,d = set(),set(range(1,8,2))
    for _ in range(m):
        modules.append(set(range(a,a+6)))
        r.update([a,a+1,a+2])
        t.update([a+3,a+4,a+5])
        for i,j in [(1,3),(3,5),(5,1),(1,4),(3,0),(5,2)]:
            es.add(edge(a+i,a+j))
        u.update([a,a+2])
        d.add(a+4)
        xn.update([a,a+2,a+4])
        a += 6
    xs = set(range(a,a+m))
    es.update(edge(x,z) for x in xs for z in xn)
    f = conflicts(r|t|xs,es)
    assert ok(r,f) and ok(t,f) and ok(xs,es)
    # Independent upper certificate for the core via seven disjoint conflicts.
    reserved = set()
    for i in range(0,8,2):
        block = next(b for b in f if {i,i+1}<=b and b<=core)
        assert not reserved&block
        reserved |= block
    for i,j in zip(tips,leaves):
        assert edge(i,j) in f and not reserved&{i,j}
        reserved.update([i,j])
    for mod in modules:
        x = min(xs)
        assert max(len(s) for s in subsets(mod) if ok(s,f))==3
        assert max(len(s) for s in subsets(mod) if ok(s|{x},f))==2
    def blockers(z,side):
        return [b-{z} for b in f if z in b and b-{z}<=side]
    forced = set()
    for z in t:
        bs = blockers(z,r)
        assert all(b&c for b,c in combinations(bs,2))
        if bs:
            common = frozenset.intersection(*bs)
            assert common
            if len(common)==1:
                forced.add(edge(z,next(iter(common))))
    for z in r:
        bs = blockers(z,t)
        if bs:
            forced.update(edge(z,i) for i in frozenset.intersection(*bs))
    assert all(edge(i,i+1) in forced for i in range(7))
    link = {e for e in es if e<=set(range(8))}
    assert not any(ok(s,forced) and all(e&s for e in link) for s in subsets(range(8)))
    assert ok(u|d,forced)
    for i in u:
        assert any(not b&d for b in blockers(i,t))
    for i in d:
        assert frozenset.intersection(*blockers(i,r))-u
    y = t-d
    assert ok(xs | y | (r-u-{0}-set(leaves)-set().union(*modules)),f)
    # Every module point on R and each core leaf is forced out.
    out = (set().union(*modules)&r)|set(leaves)
    assert all(not ok(y|{i},f) for i in out)
    assert ok((r-out)|y,f)
    assert len(out)-len(y)-(len(r)-len(t))==m-8
    assert ok(((r-out)&u)|t,f)


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(100):
        sampling(rng)
    for m in (1,9,18,32):
        control(m)
    print("100 exact sampling checks and four separation instances passed.")
