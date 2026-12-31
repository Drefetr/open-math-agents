"""Exact small checks for AdaptiveSampling.md, using rational probabilities."""
from fractions import Fraction as F
from itertools import combinations, permutations
from collections import Counter
from cut_rewiring import edge, powers, safe, conflicts


def test(t, g, users, blocks, patterns, stats):
    v = t | users
    bad = conflicts(v,g)
    choices = safe(v,g)
    assert t in choices
    assert not any(len(f)==4 and all(edge(x,y) in g for x,y in combinations(f,2))
                   for f in powers(v))
    deletes = {x:set().union(*(blocks[j] for j in patterns[x])) for x in users}
    assert all((t-deletes[x])|{x} in choices for x in users)
    internal = {f for f in bad if f<=users and len(f)==3}
    mandatory = {e for e in g if e<=users and (e in bad or
                 any(e|{z} in bad for z in t-set.union(*(deletes[x] for x in e))))}
    all_edges = {e for e in g if e<=users}
    for h in (all_edges, mandatory, set()):
        residual = mandatory-h
        triples = {f for f in internal if not any(e<=f for e in h)}
        active = []
        for j in range(len(blocks)):
            covered = {x for x in users if j in patterns[x]}
            active.append(set().union(*(e for e in h if e<=covered)))
        scale = [1 if len(a)==1 else 2 for a in blocks]
        assert all(len(a)<=s*s for a,s in zip(blocks,scale))
        load = sum(s*len(u) for s,u in zip(scale,active))
        r = 3
        b = max(len(patterns[x]) for x in users)
        rho = F(1,r**b)
        for order in permutations(range(len(blocks))):
            for B in (F(2),F(7,2),F(10)):
                # Mass, deleted set, weights, paid sum of sizes.
                states = [(F(1),set(),dict.fromkeys(users,F(1)),0)]
                for j in order:
                    out = []
                    for mass,deleted,w,bill in states:
                        z = sum(w[x] for x in active[j])
                        p = max(F(1,r),min(F(1),z/(B*scale[j])))
                        stats['interior'] += F(1,r)<p<1
                        stats['saturated'] += p==1
                        for ok,prob in ((True,p),(False,1-p)):
                            if not prob:
                                continue
                            new = {x:w[x] if j not in patterns[x] else
                                   (w[x]/p if ok else F(0)) for x in users}
                            out.append((mass*prob,deleted|blocks[j] if ok else deleted,new,
                                        bill+len(blocks[j])*ok))
                    states = out
                    assert all(sum(m*w[x] for m,_,w,_ in states)==1 for x in users)
                assert sum(m*bill for m,_,_,bill in states)<=F(sum(map(len,blocks)),r)+load/B
                moment = sum(m*2*sum(w[x]*w[y] for x,y in h) for m,_,w,_ in states)
                assert moment<=2*len(h)+B*load
                expected = F(0)
                for mass,deleted,w,_ in states:
                    live = {x for x in users if w[x]}
                    assert all(rho*w[x]<=1 and deletes[x]<=deleted for x in live)
                    # Project each residual triangle to one pair only if it survives.
                    if mass and any(f<=live for f in triples):
                        stats['triple'] += 1
                    for subset in powers(live):
                        kept = (h|residual).copy()
                        for f in triples:
                            if f<=subset:
                                kept.add(frozenset(sorted(f)[:2]))
                        if not any(e<=subset for e in kept):
                            assert (t-deleted)|subset in choices
                    expected += mass*(sum(2*rho*rho*w[x]*w[y] for x,y in h|residual)
                                     +sum(2*rho**3*w[x]*w[y]*w[z] for x,y,z in triples))
                assert expected<=rho**2*(2*len(h)+B*load)+2*(rho*r**b)**2*len(residual)+2*(rho*r**b)**3*len(triples)
                stats['orders and prices']+=1


def check_rounds():
    # Complete bipartite users, all sharing independent tips.
    sides = [set(range(7)),set(range(7,14))]
    users = {14:set.union(*sides),15:set(range(1,13)),16:set(range(2,14))}
    g = {edge(x,y) for x in sides[0] for y in sides[1]}
    history = []
    seen = set()
    for step in range(3):
        used = set()
        for t,v in users.items():
            free = v.copy()
            for e in sorted(g,key=sorted):
                if e<=free:
                    assert e not in seen
                    seen.add(e)
                    g.remove(e)
                    free -= e
                    for x in e:
                        assert edge(t,x) not in used
                        used.add(edge(t,x))
            history.append(free)
    assert all(not any(e<=v for e in g) for v in history)
    assert len(seen)==49-len(g) and len(seen)>14
    return len(seen)


if __name__=='__main__':
    print('distinct matched pairs',check_rounds())
    stats = Counter()
    t = {0,1,2,3}
    u = {4,5,6}
    # A shared tip, a second retained tip, and a bare outsider edge.
    g = {edge(4,5),edge(5,6),edge(0,4),edge(0,5),edge(1,4),edge(1,5),edge(2,6)}
    test(t,g,u,[{0},{2},{0,1,2,3}],[set()]*4+[{0},{0,2},{1}],stats)
    test(t,g,u,[{0},{2},{2,3}],[set()]*4+[{0,2},{0,2},{1}],stats)
    test(t,g,u,[{0},{1},{2,3}], [set()]*4+[{0,1},{0},{2}],stats)
    g = {edge(x,y) for x,y in combinations(u,2)}|{edge(0,4),edge(0,5)}
    test(t,g,u,[{0},{1},{1,2}],[set()]*4+[{0,1},{0,2},{1}],stats)
    print(stats)
    assert all(stats[k]>0 for k in ('interior','saturated','triple'))
