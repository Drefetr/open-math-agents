"""Finite checks for SharedCapacity. No cap-specific search."""
from itertools import combinations, product
from random import Random
from fractions import Fraction
from few_pairs import template
from seed_payment import conflicts, subsets
from return_slots import edge, independent

rng = Random(151)


def incidence(b, a, copies):
    # b prime here. The same assignment over arbitrary finite fields is in the note.
    n = b*b
    f = [(x*b+y,n+s*b+d) for x,y,s,d in product(range(b),repeat=4)
         if (x*s+d)%b==y]
    req, graph = template(2*n,f)
    assert len(req)==2*n+b**3
    ids = [(i//b, (i%b)//a) for i in range(2*n)]
    assert max(ids.count(k) for k in ids)*copies<=a
    assert all({ids[z] for z in req[i]}.isdisjoint(ids[z] for z in req[j])
               for i,j in graph)
    for _ in range(150):
        choices = set()
        for i in rng.sample(range(len(req)),len(req)):
            if all(edge(i,j) not in graph for j in choices):
                choices.add(i)
        assert len(choices)*copies<=a*len({ids[z] for i in choices for z in req[i]})
    return len(set(ids)), len(req)*copies


def sampling():
    for a,q in product([1,2,7,34],[1,2,4,7]):
        s = a*(16*q)**2
        c = (8*s)**q
        p0 = Fraction(1,4)
        assert (2*s/p0)**q == c
        for w in [0,c,9*a*q*c,16*a*q*c,20*a*q*c]:
            p = max(p0,min(1,Fraction(w,16*a*q*c)))
            if p<1:
                assert 2*w*w/(s*p) <= Fraction(c*w,8*q)
            assert a*(p-p0)<=Fraction(w,16*q*c)
    # Check the cut lemma on all triples of short requests.
    labels = set(range(6))
    requests = [s for s in subsets(labels) if len(s)==1 or
                (len(s)==2 and len(s & {0,1,2})==1)]
    for x,y,z in product(requests,repeat=3):
        if x & y and x & z and y & z:
            assert x & y & z


def host_test(v, graph):
    bad = conflicts(v,graph)
    safe = [s for s in subsets(v) if independent(s,bad)]
    cap = max(map(len,safe))
    top = rng.choice([s for s in safe if len(s)==cap])
    ext = v-top
    inc = {(x,t) for x in ext for t in top if edge(x,t) in graph}
    records = []
    for conflict in bad:
        if conflict <= ext:
            for pick in product(*[[e for e in inc if e[0]==x] for x in conflict]):
                choices = [edge(i,j) for i,j in combinations(pick,2) if i[1]!=j[1]]
                assert choices
                records.append((set(pick),rng.choice(choices)))
    projected = {e for rec,e in records}
    order = rng.sample(sorted(top),len(top))
    parts = [set(order[i:i+3]) for i in range(0,len(order),3)]
    removed = set()
    matched = set()
    for rec,chosen in records:
        if rec & removed or not any({t for x,t in rec}<=part for part in parts):
            continue
        assert chosen in projected and not matched & chosen
        matched.update(chosen)
        removed.update(rec)
    groups = [(part,{x for x,t in inc-removed if t in part}) for part in parts]
    groups += [({i},{x for x,t in removed if t==i}) for i in top]
    assert all(independent(users,bad) for part,users in groups)
    for s in safe:
        if s<=ext:
            assert len(s)<=sum(len(part) for part,users in groups if s & users)
    assert sum(len(users) for part,users in groups)<=len(parts)*cap+len(removed)
    return len(matched)//2


if __name__ == "__main__":
    sampling()
    print("distinct shores and sites:", incidence(5,2,1),incidence(3,10,3))
    v = set(range(9))
    num = m = 0
    for _ in range(180):
        graph = {edge(i,j) for i,j in combinations(v,2) if rng.random()<.35}
        if any(sum(e<=set(a) for e in graph)==6 for a in combinations(v,4)):
            continue
        m += host_test(v,graph)
        num += 1
    assert m
    print("hosts and packed records:",num,m)
