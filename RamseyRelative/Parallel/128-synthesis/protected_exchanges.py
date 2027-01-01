"""Direct checks on frozen cliques and arbitrary maximal extensions."""
from collections import Counter
from itertools import product
from random import Random
from math import exp
from record_splits import conflicts, pairs, safe, subsets, e

rng = Random(151)
counts = Counter()


def test(v,edges):
    try:
        bad = conflicts(v,edges)
    except AssertionError:
        return
    good = [a for a in subsets(v) if safe(a,bad)]
    maximal = [a for a in good if not any(safe(a|{z},bad) for z in v-a)]
    c = max(map(len,maximal))
    t = next(a for a in maximal if len(a)==c)
    for f in maximal:
        rest = v-(f|t)
        if not rest:
            continue
        j = t-f
        r = t&f
        ext = f-t
        missing = {z:next(q-{z} for q in bad if z in q and q<=(f|{z}))
                   for z in j}
        covers = {}
        cert = {}
        for x in rest:
            bs = [q-{x} for q in bad if x in q and q<=(f|{x})]
            options = [d for d in subsets(f) if all(d&p for p in bs)]
            d = rng.choice([z for z in options if len(z)==len(options[0])])
            covers[x] = d
            for y in d:
                cert[x,y] = next(p for p in bs if p&d=={y})
                counts['pair certificates']+=len(cert[x,y])==2
        assert sum(map(len,covers.values()))<=c*c
        assert sum(len(z&ext) for z in covers.values())<=c*len(ext)
        assert sum(bool(z&q) for z in covers.values()
                   for q in missing.values())<=2*c*len(j)

        def cover(a):
            return frozenset().union(*(covers[x] for x in a))

        for owners in subsets(rest)[1:]:
            if not safe(owners,edges):
                continue
            private = {x:{y for y in covers[x] if not cert[x,y]&cover(owners-{x})}
                       for x in owners}
            # Formula (1) applies for any privacy counts.
            out = {}
            for a in subsets(owners):
                start = (f-cover(a))|a
                assert safe(start,bad)
                out[a] = [w for w in maximal if start<=w]
                assert out[a]
                q = sum(len(covers[x]) for x in a)
                b = sum(len(private[x]&r) for x in a)
                loss = sum(len(covers[x]&ext) for x in a)
                u = sum(bool(covers[x]&p) for x in a for p in missing.values())
                for w in out[a]:
                    jump = len(t-w)-len(j)
                    assert b-u<=jump<=q-loss
                    assert len(f)-len(w)<=min(q-len(a),jump+loss-len(a))
                    counts['old returns']+=len(j&w)
                    counts['extensions']+=1
            for a,h in product(out,repeat=2):
                bill = sum(len(private[x]&r) for x in a-h)
                for p,z in product(out[a],out[h]):
                    assert len((z-p)&r)>=bill
                    counts['comparisons']+=1
            counts['overlapping covers']+=sum(len(covers[x]) for x in owners)>len(cover(owners))


for _ in range(100):
    v = frozenset(range(rng.randint(6,10)))
    test(v,{p for p in pairs(v) if rng.random()<.38})

# A common payment can be shared, with private payments at the same owners.
test(frozenset(range(7)),{e(i,3) for i in range(3)}|{e(i,i+4) for i in range(3)})
assert all(counts[k] for k in ('old returns','pair certificates','overlapping covers'))
# Exact weight distribution used in the code selection estimate.
for _ in range(60):
    weights = [rng.randrange(1,13) for _ in range(rng.randrange(3,130))]
    dist = Counter({0:1})
    for w in weights:
        dist.update({a+w:b for a,b in dist.items()})
    total = sum(weights)
    low = sum(b for a,b in dist.items() if 4*a<total)
    assert low/2**len(weights)<=exp(-total/(8*max(weights)))
    counts['weighted tails']+=1
print(dict(counts))
