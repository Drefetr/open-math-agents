"""Direct checks of the finite ExtensionPacking implications."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product, permutations
from math import comb
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

rng = Random(151)
count = Counter()


def witness(x, near, g, c, edges, bad, v):
    size = len(x)
    fam = [q-x for q in bad if q&x]
    outside = v-x
    hit = next(z for z in subsets(outside) if all(z&q for q in fam))
    assert rank(outside-hit,conflicts(outside-hit,edges))<=c-g-size-1
    assert size+len(hit)<=(c+1)*size
    options = [[q-x for q in near if x-{i}<=q] for i in sorted(x)]
    assert all(options)
    for choice in product(*options):
        y = dict(zip(sorted(x),choice))
        k = {i:g-c+len(y[i])+size+1 for i in x}
        tips = {}
        for i in x:
            assert k[i]>=2
            assert all(not safe(x|(y[i]-z),bad)
                       for z in subsets(y[i]) if len(z)<k[i])
        used = set()
        for i,j in combinations(x,2):
            a = y[i]&y[j]
            d = {z for z in a if frozenset((i,j,z)) in bad}
            assert not d&used
            used.update(d)
            assert all(not d&y[l] for l in x-{i,j})
            assert safe(x|(a-d),bad)
            tips[i,j] = tips[j,i] = d
            count['common tips']+=len(d)
        for i in x:
            total = 0
            for j in x-{i}:
                p = max(0,k[i]-len(y[i]-y[j]))
                assert p==max(0,k[j]-len(y[j]-y[i])) and p<=len(tips[i,j])
                total+=p
                for l in x-{i,j}:
                    assert len(y[i]-(y[j]&y[l]))>=k[i]
                    count['triple tests']+=1
            assert total<=k[i]
            count['tight rows']+=total==k[i]
        count['banks']+=1


def test(v,edges):
    try:
        bad = conflicts(v,edges)
    except AssertionError:
        return
    goods = [q for q in subsets(v) if safe(q,bad)]
    c = max(map(len,goods))
    for g in range(min(c,2)):
        near = [q for q in goods if len(q)>=c-g]
        failures = []
        for x in goods:
            if any(t<=x for t in failures) or any(x<=t for t in near):
                continue
            failures.append(x)
            witness(x,near,g,c,edges,bad,v)
        rng.shuffle(failures)
        for b in range(1,c+1):
            w = v
            for x in failures:
                if len(x)<=b and x<=w:
                    w = w-x
            # Use the smallest valid local sample size instead of a Ramsey table.
            m = 1+max(len(z) for z in subsets(w)
                      if rank(z,conflicts(z,edges))<b)
            if m>len(w):
                continue
            s = rng.randrange(b)
            homes = []
            rng.shuffle(near)
            for q in near:
                if all(len(q-h)>s for h in homes):
                    homes.append(q)
            total = 0
            for h in homes:
                k = len(h&w)
                total+=sum(comb(k,j)*comb(len(w)-k,m-j)
                           for j in range(b-s,m+1))
            assert Fraction(total,comb(len(w),m))>=1
            for z in combinations(w,m):
                assert any(len(set(z)&h)>=b-s for h in homes)
            count['cover tests']+=1


v = frozenset(range(4))
test(v,set(pairs(v))-{e(2,3)})
assert count['tight rows']>=2
# Include random examples with genuine three-omission witnesses.
for _ in range(110):
    v = frozenset(range(rng.randint(6,9)))
    test(v,{p for p in pairs(v) if rng.random()<.39})
def allocate(sources, candidates, demands, excluded):
    used = set()
    for x in sources:
        for _ in range(demands[x]):
            q = next(z for z in candidates[x] if not z&(used|excluded[x]))
            used.update(q)
            count['joint assignments']+=1


# Overlapping candidate lists with whole pair supports, singletons,
# and source-dependent exceptions. Exercise every processing order.
for order in permutations(range(3)):
    fam = {i:[frozenset((j, j+20)) if (i+j)%2 else frozenset((j,))
              for j in range(18)] for i in order}
    allocate(order,fam,{i:2 for i in order},{i:{i,i+1} for i in order})
assert count['triple tests'] and count['cover tests']
print(dict(count))
