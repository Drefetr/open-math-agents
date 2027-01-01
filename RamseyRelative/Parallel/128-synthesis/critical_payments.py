"""Small direct checks for CriticalPayments. No Ramsey table."""
from collections import Counter
from random import Random
from record_splits import conflicts, pairs, e, rank, safe, subsets
from active_contacts import closure

rng = Random(151)
counts = Counter()


def answered(s, lists):
    return {i for i,bs in lists.items() if safe(s,bs)}


def tight(s,d,h,a,full,live):
    # For arbitrary projections the smallest possible neighbourhood on
    # any pivot subset is the minimum cover of all its blockers.
    labels = set(full)
    private = Counter()
    for i in labels-a:
        bs = [b for b in live[i] if b<=s]
        if len(bs)==1:
            private.update(bs[0])
    assert max(private.values(), default=0)<=h
    for z in subsets(s):
        t = answered(s-z,live)-a
        assert len(t)<=h*len(z)
        # For all J at once, test the deleted-neighbours inequality
        # by further removal of every possible cover.
        for u in subsets(s-z):
            j = answered(s-z-u,full) & (a|t)
            assert len(j)<=d+len(z)+len(u)
            counts["cover tests"]+=1
    counts["positive omitted bill"]+=int(d>0 and h>1)


def thin(data,h,full,live):
    candidates = [(i,b) for i in live for b in live[i]]
    rng.shuffle(candidates)
    for i,b in candidates:
        live[i].remove(b)
        if any(len(answered(s,live))>h*d for s,d in data):
            live[i].add(b)
    certified = set()
    for s,d in data:
        a = answered(s,live)
        assert len(a)<=h*d
        if len(a)!=h*d:
            continue
        tight(s,d,h,a,full,live)
        for i in set(live)-a:
            bs = [b for b in live[i] if b<=s]
            if len(bs)==1:
                assert h*d<=len(live)-1
                certified.add((i,bs[0]))
    assert certified=={(i,b) for i in live for b in live[i]}
    counts["certificates"]+=len(certified)


def pack(labels,v,g,bad,frozen,live,h,cap):
    used = set()
    while True:
        graph,active,cert = closure(labels,v,g,bad)
        f = conflicts(labels|v,graph)
        eligible = {i:{b for b in live[i] if b<=active[i]} for i in labels}
        rows = {i:set().union(*eligible[i]) for i in labels}
        owners = {x:{i for i in labels if x in rows[i]} for x in v}
        for i in labels:
            for b in live[i]-eligible[i]:
                if b<=v:
                    assert len(b)==2 and b in f
                    counts["lost tip"]+=1
        iso = {i:{x for x in rows[i] if not any(
            e(x,y) in graph for y in rows[i]-{x})} for i in labels}
        for s in subsets(v):
            if not safe(s,f):
                continue
            assert safe(s,frozen)
            passes = {i for i in labels if not s&iso[i] and
                      not any(c<=s&rows[i] for c in graph)}
            assert passes<=answered(s,live)
            assert len(passes)<=h*(cap-len(s))
        shared = [x for x in v if len(owners[x])>1]
        if shared:
            x = rng.choice(shared)
            entries = [(i,x) for i in rng.sample(sorted(owners[x]),2)]
            counts["overlap"]+=1
        else:
            union = set().union(*rows.values())
            extra = set().union(*iso.values())
            obstructions = [c for c in f|graph if c<=union and
                            (c in f or c&extra)]
            options = []
            for c in obstructions:
                entries = [(next(iter(owners[x])),x) for x in c]
                pivots = {i for i,x in entries}
                assert len(pivots)>=2
                for p in pairs(pivots):
                    if p not in used:
                        options.append((entries,p))
            if not options:
                break
            entries,p = rng.choice(options)
            used.add(p)
            counts["crossing"]+=1
        pay = set()
        for i,x in entries:
            b = next(b for b in eligible[i] if x in b)
            for y in b:
                pay.update(cert[i,y])
        assert pay<=v and 1<=len(pay)<=24
        v = v-pay


def trials():
    labels = set(range(4))
    v = set(range(4,11))
    for _ in range(180):
        g = {p for p in pairs(labels|v) if p&v and rng.random()<.3}
        try:
            bad = conflicts(labels|v,g)
        except AssertionError:
            continue
        cap = rank(labels|v,bad)
        original,_,_ = closure(labels,v,g,bad)
        f = conflicts(labels|v,original)
        data = [(s,cap-len(s)) for s in subsets(v) if safe(s,f)]
        full = {i:{c-{i} for c in f if i in c} for i in labels}
        live = {i:set(bs) for i,bs in full.items()}
        for h in (1,2,3,4):
            thin(data,h,full,live)
            pack(labels,v,g,bad,f,live,h,cap)
        counts["hosts"]+=1


if __name__=="__main__":
    trials()
    assert min(counts[k] for k in ("overlap","crossing","positive omitted bill",
                                    "certificates","cover tests"))>0
    print(counts)
