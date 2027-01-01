"""Exact small checks of overlap transfer and copying, with frozen and new tips."""
from itertools import combinations, product
from random import Random


def subs(v):
    return [frozenset(s) for i in range(len(v)+1) for s in combinations(v,i)]


def constraints(v,edges):
    edges = {e for e in edges if e<=v}
    tri = {frozenset(s) for s in combinations(v,3)
           if all(frozenset(e) in edges for e in combinations(s,2))}
    return tri | {e for e in edges if not any(e<=s for s in tri)}


def safe(v,edges):
    f = constraints(v,edges)
    return {s for s in subs(v) if all(not e<=s for e in f)}


def price(e,y,ok):
    return len(e)-max(len(a) for a in subs(e) if a|y in ok)


def transfer(v,edges):
    ok = safe(v,edges)
    c = max(map(len,ok))
    r = min((s for s in ok if len(s)==c),key=sorted)
    count = 0
    for s in ok:
        for y in subs(s-r):
            if not y:
                continue
            w = max((u for u in ok if not u&(s|r)),key=len)
            best = max((u for u in subs(w) if u|y in ok),key=len)
            p = price(w,y,ok)-len(y)-(c-len(w))-(c-len(s))
            q = price(r,y,ok)-len(y)-(c-len(best|y))
            assert p+q == price(r,y,ok)-len(y)-(c-len(s))-2*(c-len(w))
            count += 1
    return count


def control(t,kind):
    # K(t,t) and a labelled fan, optionally with alternate tips.
    v = frozenset(range(4*t+1+(t-1 if kind else 0)))
    x = 2*t
    r = frozenset(range(t,2*t))|frozenset(range(x+1,4*t+1))
    pairs = list(product(range(t),range(t,2*t)))
    for i in range(t):
        a,b = x+1+2*i,x+2+2*i
        pairs.extend([(x,a),(x,b),(a,b)])
        if kind and i<t-1:
            pairs.extend([(4*t+i+1,a),(4*t+i+1,b)])
    return v,{frozenset(p) for p in pairs},r,frozenset((0,x))


def packet(s,x,r,f,t,h,c):
    active = s&x
    q = len(active)
    assert c-len(s)<h*q
    p = set()
    for i in active:
        blocks = [e-{i} for e in f if i in e and e-{i}<=r]
        assert len(blocks)==t
        for a in blocks:
            p.add(min(a-s))
    assert len(p)==q*t
    used = set()
    records = []
    for e in sorted(f,key=sorted):
        if e<=(s-x)|p and not used&e:
            assert e&p and e&(s-x-r)
            used.update(e)
            records.append(e)
    assert 3*len(records)>=h*q
    return records


def run():
    rng = Random(151)
    trials = 0
    for _ in range(30):
        v = frozenset(range(7))
        e = {frozenset(p) for p in combinations(v,2) if rng.random()<.38}
        if any(all(frozenset(p) in e for p in combinations(s,2))
               for s in combinations(v,4)):
            continue
        trials += transfer(v,e)
    t,h = 3,1
    v,e,r,x = control(t,False)
    ok = safe(v,e)
    c = max(map(len,ok))
    assert c==len(r) and r in ok
    assert max(t*len(s&x)-len(s&x)-c+len(s) for s in ok)==t-1
    for k in (set(),{1},{t},{2*t},{2*t+1},{0,1}):
        choices = safe(v-k,e)
        assert choices<=ok
        for u in subs(x-k):
            single = all(max((len(s) for s in choices if i in s),default=-1)+h<=c
                         for i in u)
            rank = max(len(s)+h*len(s&u) for s in choices)
            assert single==(rank<=c)
            if k=={1} and u==x:
                assert rank==max(map(len,choices))==c and h*len(u)>len(k)
            if not k and u==x:
                assert rank>c
    # An actual triangle must pay for a return when the alternate tips survive.
    v,e,r,x = control(t,True)
    ok = safe(v,e)
    assert max(map(len,ok))==len(r)
    s = frozenset(range(t))|{2*t}|frozenset(range(2*t+2,4*t+1,2))|{4*t+1,4*t+2}
    assert s in ok and len(s)==len(r)
    records = packet(s,x,r,constraints(v,e),t,h,len(r))
    assert any(len(a)==3 for a in records)
    assert frozenset((2*t+1,2*t+2)) in constraints(v-{2*t,4*t+1},e)
    print("Bridge identities:",trials,"; copy and triangle checks passed.")


if __name__=="__main__":
    run()
