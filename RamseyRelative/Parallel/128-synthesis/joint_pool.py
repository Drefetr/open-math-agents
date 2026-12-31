"""Local checks for JointPool.md. No first-failure or Ramsey assumptions."""
from itertools import combinations, product
from random import Random
from cut_rewiring import edge, conflicts, powers, safe
from boundary_forests import matching


def inside(g,v):
    return {e for e in g if e<=v}


def minimal(sets):
    out = []
    for s in sorted(set(sets),key=len):
        if not any(f<=s for f in out):
            out.append(s)
    return out


def row_pairs(v,g):
    ind = [t for t in powers(v) if not inside(g,t)]
    return [(a,b) for a in ind for b in ind if not a&b]


def blocked(choices,bad,i,h):
    return [t for t in choices if len(t)>=h and inside(bad,t|{i})]


def supports(v,g,bad,i,h):
    p = v-{i}
    tests = minimal(blocked(safe(p,inside(g,p)),bad,i,h))
    witnesses = []
    for t in tests:
        tips = [[y for y in p-t if e|{y} in bad] for e in inside(g,t)]
        witnesses.append(minimal(t|frozenset(q) for q in product(*tips)))
    # For each row pair one surviving missed test is needed for failure.
    failures = [frozenset()]
    for a,b in row_pairs(p,g):
        miss = [w for t,ws in zip(tests,witnesses)
                if not (a&t and b&t) for w in ws]
        failures = minimal(f|w for f in failures for w in miss)
        if not failures:
            break
    return minimal(w for ws in witnesses for w in ws), failures


def case(v,g,pool,h,rng):
    bad = conflicts(v,g)
    original = set(safe(v,g))
    cap = max(map(len,original))
    assert h<=cap-len(pool)+1
    lists = {i:supports(v,g,bad,i,h) for i in pool}
    states = []
    for opened in powers(v):
        w = v-opened
        old = inside(g,w)
        choices = safe(w,old)
        pairs = row_pairs(w,old)
        can_return, doubles = set(), {}
        for i in pool&opened:
            tests = blocked(choices,bad,i,h)
            rows = next(((a,b) for a,b in pairs
                         if all(a&t and b&t for t in tests)),None)
            r,d = lists[i]
            assert (not tests)==all(opened&s for s in r)
            assert (rows is not None)==all(opened&s for s in d)
            if not tests:
                can_return.add(i)
            if rows is not None:
                doubles[i] = rows
        # Best roles for this opening, including labels with no tests.
        a = can_return
        d = set(doubles)-a
        states.append((5*len(a)+2*len(d)-len(opened),a,d,opened))
        sites = set(product(d,(0,1)))
        f = old|{edge((i,0),(i,1)) for i in d}
        f.update(edge((i,j),y) for i,j in sites for y in doubles[i][j])
        for s in safe(w|sites,f):
            assert len(s)<=cap-len(a)
            if len(s&w)>=h:
                assert ((s&w)|a|{i for i,j in s&sites}) in original

    opt,a,d,opened = max(states,key=lambda t:t[0])
    for aim in (True,False):
        direct,charged = [],[]
        for i,(ret,dbl) in lists.items():
            for family,num in ((ret,3),(dbl,1)):
                proj = {rng.choice(tuple((s&opened or s) if aim else s))
                        for s in family}
                direct.extend([proj]*num)
                charged.extend([proj|{i}]*(num if num==3 else 2))
        assert len(direct)-matching(direct)<=opt
        deficit = len(charged)-matching(charged)
        assert deficit<=opt
        if aim:
            assert deficit==opt
    return len(states),opt


def module():
    u,v = 'u','v'
    g = set()
    def cycle(xs):
        g.update(edge(a,b) for a,b in zip(xs,xs[1:]+xs[:1]))
    tips,ordinary,cycles = set(),[],[]
    for j in range(4):
        base = [(j,y) for y in range(5 if j<2 else 2)]
        w,z = (j,'w'),(j,'z')
        tips.add(w)
        other = [w]+[(j,y) for y in range(5,9)]
        for ends,a,b in ((base,u,w),(other,v,z)):
            cycle(ends)
            g.update(edge(i,y) for i in (a,b) for y in ends)
            ordinary.append((a,frozenset(ends[-2:]),b))
            if len(ends)==5:
                cycles.append((a,set(ends),b))
    points = set().union(*g)
    bad = conflicts(points,g)
    assert all(len(e)==3 for e in bad)
    assert all(not inside(g,{y for y in points-e if e|{y} in bad}) for e in g)
    assert len(set().union(*(e|{b} for a,e,b in ordinary)))==24
    for a,e,b in ordinary:
        assert e|{a} in bad and e|{b} in bad
    for a,ends,b in cycles:
        assert all(e|{b} in bad and e|{a} in bad for e in inside(g,ends))
        assert all(not all(s&e and t&e for e in inside(g,ends))
                   for s,t in row_pairs(ends,g))
    p = points-tips-{u,v}
    after = conflicts(p,inside(g,p))
    assert all(e in after for e in inside(g,{y for y in p if edge(u,y) in g}))
    rows = [{(j,k) for j in range(4) for k in ks} for ks in ((5,7),(6,8))]
    assert all(not inside(g,s) for s in rows)
    assert all(all(e&s for s in rows) for e in inside(g,set.union(*rows)))


def threshold_control(n):
    cycle = set(range(n))
    v = cycle|{n,n+1}
    g = {edge(i,(i+1)%n) for i in cycle}|{edge(i,j) for i in cycle for j in (n,n+1)}
    bad = conflicts(v,g)
    assert max(map(len,safe(v,g)))==n
    low = supports(v,g,bad,n,1)
    high = supports(v,g,bad,n,n)
    assert low[1] and high[0] and not high[1]


if __name__=='__main__':
    rng = Random(151)
    v,pool = set(range(6)),{0,1}
    results = []
    for _ in range(30):
        g = {edge(i,j) for i,j in combinations(v,2)
             if {i,j}!=pool and rng.random()<.39}
        if any(len(inside(g,set(q)))==6 for q in combinations(v,4)):
            continue
        cap = max(map(len,safe(v,g)))
        for h in {1,cap-1}:
            results.append(case(v,g,pool,h,rng))
    module()
    threshold_control(5)
    threshold_control(7)
    print(len(results),'graph/threshold tests,',sum(n for n,_ in results),
          'openings, mixed module passed')
