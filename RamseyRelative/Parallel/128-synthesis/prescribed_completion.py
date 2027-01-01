"""Finite regressions for PrescribedCompletion. Standard library only."""
from itertools import combinations
from random import Random

from seed_payment import conflicts, subsets


def edge(a, b):
    return frozenset((a, b))


def ok(s, f):
    return not any(e <= s for e in f)


def clauses(x, r, t, p, edges, f):
    link = {a for a in r|t if edge(a,x) in edges}
    inside = {e for e in edges if e <= link}
    forced = {a for a in link if edge(a,x) in f}
    def passes(z):
        return forced <= z and all(z&e for e in inside) and ok(z,p)
    solutions = [z for z in subsets(link) if passes(z)]
    # Solve again on the nontrivial nominated components.
    components = []
    for e in inside&p:
        merged = set(e)
        for c in list(components):
            if c&e:
                merged.update(c)
                components.remove(c)
        components.append(merged)
    chosen = []
    for bits in subsets(range(len(components))):
        z = link.copy()
        for i,c in enumerate(components):
            z -= c & (t if i in bits else r)
        if passes(z):
            chosen.append(z)
    assert bool(chosen) == bool(solutions)
    return solutions


def trial(v, edges, rng):
    f = conflicts(v,edges)
    safe = [a for a in subsets(v) if ok(a,f)]
    cap = max(map(len,safe))
    r = rng.choice([s for s in safe if len(s)==cap])
    t = rng.choice([s for s in safe if not s&r])
    d = cap-len(t)
    def complete(y):
        options = [a for a in subsets(r) if ok(a|y,f)]
        k = max(map(len,options))
        return [a for a in options if len(a)==k]
    h = max(cap-len(complete(y)[0])-len(y)-d for y in subsets(t))
    def blockers(x,s):
        return [e-{x} for e in f if x in e and e-{x} <= s]
    z = set()
    steps = 0
    while True:
        options = [a|b for x in t for a,b in combinations(blockers(x,r-z),2)
                   if not a&b]
        if not options:
            break
        z.update(rng.choice(options))
        steps += 1
    assert len(z)<=4*steps and steps<=h+d
    rr = r-z
    good, targets = {}, {}
    for candidate in sorted(v-r-t):
        nominations = {}
        for x in sorted(t):
            bs = blockers(x,rr)
            if bs:
                nominations[x] = {rng.choice(sorted(frozenset.intersection(*bs)))}
        for x in sorted(rr):
            bs = blockers(x,t)
            if bs:
                nominations[x] = rng.choice(bs)
        p = {edge(x,y) for x in nominations for y in nominations[x]}
        sol = clauses(candidate,rr,t,p,edges,f)
        if sol:
            z0 = good[candidate] = rng.choice(sol)
            targets[candidate] = {y for x in z0 for y in nominations.get(x,())}
            assert not targets[candidate]&z0
    b = len(good)
    assert b*b <= (h+2*d+len(z))*((cap+1)*b+6*cap**3)
    trials = joint = 0
    for xs in subsets(good):
        if not ok(xs,edges):
            continue
        omissions = frozenset().union(*(good[x] for x in xs))
        if any(targets[x]&omissions for x in xs):
            continue
        u = omissions&rr
        y = t-omissions
        for a in complete(y):
            assert ok((a&u)|t,f) and len(a&u)<=d
            assert ok(y|(a-z-u)|xs,f)
            assert cap-len(a)-len(y)-d >= len(xs)-2*d-len(z)
            trials += 1
            joint += int(len(xs)>1)
    return trials, joint, steps, sum(map(len,targets.values()))


def obstruction():
    # A local clause control. The two safe shores need not be maxima.
    x = 20
    r = frozenset(range(0,15,2)) | frozenset(range(16,20))
    t = frozenset(range(1,15,2))
    e = {edge(i,i+1) for i in range(7)} | {edge(i,x) for i in range(8)}
    e.update([edge(0,4),edge(3,7)])
    p = set()
    for i in range(7):
        tip = 14-i
        # Owner i+1 has opposite-shore pair i,tip.
        e.update([edge(i,tip),edge(i+1,tip)])
        p.add(edge(i+1,i))
        if i+1 in r:
            p.add(edge(i+1,tip))
        else:
            # Force the forward target i by a second tip.
            e.update([edge(i,16+i//2),edge(i+1,16+i//2)])
    f = conflicts(r|t|{x}, e)
    assert ok(r,f) and ok(t,f)
    for a in r|t:
        bs = [w-{a} for w in f if a in w and w-{a} <= (r if a in t else t)]
        assert len(bs) <= (2 if a in t else 1)
        if a in t and bs:
            assert len(frozenset.intersection(*bs))==1
        if bs:
            assert len([b for b in bs[0] if edge(a,b) in p]) >= (2 if a in r else 1)
    assert not clauses(x,r,t,p,e,f)
    assert clauses(x,r,t,set(),e,f)
    # An odd cycle with mixed edges alone nominated can still pass.
    r = frozenset([0,1,4,5])
    t = frozenset([2,3,6])
    e = {edge(i,(i+1)%7) for i in range(7)} | {edge(i,x) for i in range(7)}
    p = {w for w in e if w&r and w&t}
    assert clauses(x,r,t,p,e,conflicts(r|t|{x},e))


if __name__ == "__main__":
    obstruction()
    rng = Random(151)
    rows = []
    v = frozenset(range(9))
    for _ in range(150):
        e = {edge(a,b) for a,b in combinations(v,2) if rng.random()<.4}
        if not any(all(edge(a,b) in e for a,b in combinations(w,2))
                   for w in combinations(v,4)):
            rows.append(trial(v,e,rng))
    counts = tuple(map(sum,zip(*rows)))
    assert min(counts)>0
    print(len(rows), "graphs. Completions, joint checks, cleaning rounds, recorded targets:", *counts)
