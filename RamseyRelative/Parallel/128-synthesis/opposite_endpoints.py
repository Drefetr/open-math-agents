"""Finite checks for OppositeEndpoints.md. Uses actual erasure witnesses."""
from itertools import combinations
from random import Random
from collections import Counter
from cut_rewiring import edge, powers, conflicts, safe
from boundary_forests import matching


def audit(g, bad, choices, t, labels, records, independent, stats):
    adj = lambda x,u: {z for z in u if edge(x,z) in g}
    private = {v:next(iter(adj(v,labels))) for v in t if len(adj(v,labels))==1}
    shared = sum(len(adj(v,labels)) for v in t if len(adj(v,labels))>1)
    first = {}
    missing, co, end = set(), set(), set()
    bills = [0,0]
    for i,x,w in records:
        s = w-{x}
        end.add(x)
        assert s in choices and w-{i} in choices
        new = s-t-first.keys()
        fresh = t-s-missing
        for mode,d in enumerate(({v for v in fresh if v in private and private[v] not in first},fresh)):
            restored = (s-new)|d
            hits = [f for f in bad if f<=restored]
            assert all(len(f)==3 and len(f&d)==1 and f-d not in co for f in hits)
            if mode==0:
                assert not any(f&labels for f in hits)
            for f in hits:
                y,z = f-d
                if y in t or z in t:
                    if y in t:
                        z,y = y,z
                    assert z in first[y]
            bill = matching([{f-{v} for f in hits if v in f} for v in d])
            assert len(d)<=len(new)+bill
            bills[mode] += bill
        first.update({v:t-s for v in new})
        missing |= t-s
        co.update(e for e in g if e<=s)
    u = labels&first.keys()
    y = first.keys()-labels
    a = len(first)
    cost = sum(len(adj(i,first[i])) for i in u)
    p = sum(e<=y for e in g)+sum(len(adj(z,first[z])) for z in y)
    cross = sum(len(adj(z,u)) for z in y)
    assert cost<=shared+a+bills[0] and bills[0]<=p
    assert len(missing)<=a+bills[1] and bills[1]<=p+cost+cross
    assert max(len(b) for b in independent if b<=end-t)<=len(missing)
    assert len(missing)<=2*a+shared+2*p+cross
    stats['orders']+=1
    stats['private charges']+=bills[0]
    stats['full charges']+=bills[1]
    stats['shared']+=bool(shared)


if __name__=='__main__':
    rng = Random(151)
    stats = Counter()
    v = set(range(9))
    for _ in range(80):
        g = set()
        for x,y in combinations(v,2):
            common = {z for z in v if edge(x,z) in g and edge(y,z) in g}
            if rng.random()<0.5 and not any(e<=common for e in g):
                g.add(edge(x,y))
        bad = conflicts(v,g)
        choices = safe(v,g)
        independent = [s for s in choices if not any(e<=s for e in g)]
        c = max(map(len,choices))
        tops = [s for s in choices if len(s)==c]
        excess = [s for s in powers(v) if len(s)==c+1]
        witnesses = {}
        for e in g:
            newbad = conflicts(v,g-{e})
            witnesses[e] = [w for w in excess if not any(f<=w for f in newbad)]
        for t in tops[:4]:
            for labels in independent:
                if labels&t or not labels:
                    continue
                records = [(i,x,w) for i in labels for x in v
                           for w in witnesses.get(edge(i,x),[])]
                if records:
                    rng.shuffle(records)
                    audit(g,bad,choices,t,labels,records,independent,stats)
    print(stats)
    assert min(stats[key] for key in ('orders','private charges','full charges','shared'))>0
