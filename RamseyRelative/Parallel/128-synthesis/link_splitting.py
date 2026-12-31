"""Exact branching checks for LinkSplitting.md, with rational weights."""
from fractions import Fraction as F
from itertools import combinations, permutations
from collections import Counter
from cut_rewiring import edge, powers, safe, conflicts


def branches(w,users,easy,h,s,B,r,stats):
    # easy is an equally weighted list of independent sets, possibly overlapping.
    q = {x:F(sum(x in a for a in easy),len(easy)) for x in users}
    assert all(not any(e<=a for e in h) for a in easy)
    hard = {x for x in users if not q[x]}
    z = sum(w[x] for x in hard)
    p = max(F(1,r),min(F(1),z/(B*s)))
    stats['interior'] += F(1,r)<p<1
    stats['saturated'] += p==1
    if p==1:
        return [(F(1),True,w.copy())]
    # s^2 is the number of available independent classes.
    left = set(hard)
    mass = [(1-p,False,set())]+[(p/(2*len(easy)),True,a) for a in easy]
    while True:
        nbr = [{y for y in left if edge(x,y) in h} for x in left]
        a = next((a for a in nbr if sum(w[y] for y in a)*s*s>z),None)
        if a is None:
            break
        assert not any(e<=a for e in h)
        mass.append((p/(4*s*s),True,a))
        stats['peels']+=1
        left -= a
    assert len(mass)-len(easy)-1<=s*s
    stats['live residual edge']+=any(w[x]*w[y] and {x,y}<=left for x,y in h)
    mass.append((p/4,True,left))
    mass.append((1-sum(m for m,_,_ in mass),True,set()))
    assert all(m>=0 for m,_,_ in mass)
    inc = {x:sum(m for m,_,a in mass if x in a) for x in users}
    out = []
    for prob,paid,a in mass:
        if not prob:
            continue
        new = w.copy()
        for x in users:
            new[x] = w[x]/inc[x] if x in a else F(0)
        out.append((prob,paid,new))
    assert sum(m for m,paid,_ in out if paid)==p
    assert all(sum(m*u[x] for m,_,u in out)==w[x] for x in w)
    moment = lambda u:sum(2*u[x]*u[y] for x,y in h)
    after = sum(m*moment(u) for m,_,u in out)
    assert after-moment(w)<=4*B*z/s
    assert p<=F(1,r)+z/(B*s)
    return out


def audit(v,g,t,patterns,menus,s,stats):
    bad = conflicts(v,g)
    choices = safe(v,g)
    assert t in choices and all((t-patterns[x])|{x} in choices for x in v-t)
    assert all(not any(edge(x,y) not in g for y in patterns[x]) for x in v-t)
    h = {e for e in g if e<=v-t}
    users = {j:{x for x in v-t if j in patterns[x]} for j in t}
    for r,B in [(3,F(5,2)),(2,F(10)),(4,F(1))]:
        cap = {x:F(1) for x in v-t}
        load = F(0)
        for j in t:
            for x in users[j]:
                q = F(sum(x in a for a in menus[j]),len(menus[j]))
                cap[x] *= 2*r/q if q else 4*r*s*s
                load += 0 if q else F(1,s)
        for order in permutations(t):
            states = [(F(1),set(),dict.fromkeys(v-t,F(1)))]
            for j in order:
                new = []
                for prob,paid,w in states:
                    for m,ok,u in branches(w,users[j],menus[j],h,s,B,r,stats):
                        new.append((prob*m,paid|{j} if ok else paid,u))
                states = new
            assert sum(p*len(d) for p,d,_ in states)<=F(len(t),r)+load/B
            assert sum(p*sum(2*w[x]*w[y] for x,y in h) for p,_,w in states)<=2*len(h)+4*B*load
            for p,d,w in states:
                live = {x for x in w if w[x]}
                assert all(w[x]<=cap[x] and patterns[x]<=d for x in live)
                for a in powers(live):
                    if not any(e<=a for e in h):
                        assert not any(e<=(t-d)|a for e in bad)
            stats['terminal states']+=len(states)


if __name__=='__main__':
    stats = Counter()
    v = set(range(8))
    t = {5,6,7}
    g = {edge(x,(x+1)%5) for x in range(5)}|{edge(x,j) for j in t for x in range(5)}
    pat = {x:t-{5+x%3} for x in v-t}
    audit(v,g,t,pat,{5:[set()],6:[{0,2},{0}],7:[{0,3},{1,4}]},2,stats)
    audit(v,g,t,pat,{j:[set()] for j in t},1,stats)
    # A complete two-shore link with two shared tips.
    g = {edge(x,y) for x in range(2) for y in range(2,5)}|{edge(x,j) for j in t for x in range(5)}
    audit(v,g,t,{x:t for x in v-t},{5:[{0,1},{2,3,4}],6:[{0}],7:[set()]},2,stats)
    assert all(stats[k] for k in ('interior','saturated','peels','live residual edge'))
    print(stats)
