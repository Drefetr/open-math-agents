"""Direct checks of the finite exchange and thinning argument."""
from collections import Counter
from functools import lru_cache
from math import ceil, comb, exp, log2
from random import Random
from record_splits import conflicts, e, pairs, rank, safe, subsets

rng = Random(151)
counts = Counter()


def check(t,s,edges,j,w):
    c = len(t)
    bad = conflicts(t|s, edges)
    assert safe(t,bad) and safe(s,bad) and rank(t|s,bad)==c
    L = max(sum(e(x,v) in edges for x in t) for v in s)
    removals = subsets(t)

    @lru_cache(None)
    def cover(a):
        return next(d for d in removals if safe((t-d)|a,bad))

    def f(a):
        return len(cover(a))

    assert w>=4*L and f(s)>=j+w
    k = ceil(log2(8*L*c/w))
    h = w/(4*k)
    order = sorted(s)
    if j or c!=11:
        rng.shuffle(order)
    prefixes = [frozenset(order[:i]) for i in range(len(s)+1)]
    p = next(a for a in prefixes if f(a)>=j)
    u = next(a for a in prefixes if f(a)>=j+w-L)-p
    for _ in range(k):
        draws = subsets(u)
        low = [x for x in draws if f(p|x)<=f(p|u)-h]
        if 4*len(low)>=len(draws):
            break
        u = next(x for x in draws if 2*len(x)<=len(u) and x not in low)
    else:
        raise AssertionError("failed to find a halving stage")
    for y in low:
        b = p|y
        d = cover(b)
        assert j<=len(d)<=j+w
        assert all(not safe((t-d)|b|{v},bad) for v in d)
        used = set()
        pack = []
        for q in sorted(bad,key=lambda q:(-len(q),tuple(sorted(q)))):
            if q<=t|p|u and not q&(d|used):
                assert q&(u-y)
                used.update(q&t)
                pack.append(q)
                counts['paired exterior']+=len(q&s)==2
                counts['paired top']+=len(q&t)==2
        m = len(pack)
        assert m>=h/2
        assert max(sum(v in q for q in pack) for v in u)<=L
        fail = 0
        for x in draws:
            a = p|x
            hit = [q for q in pack if q<=t|a]
            fail+=8*len(hit)<m
            if x in low and hit:
                assert len(cover(a)-d)>=len(hit)
                # Even all possible later additions must omit enough
                # exterior labels. Check the necessary hitting condition.
                assert all(len(q&a)>0 and not q&d for q in hit)
                counts['directed comparisons']+=1
        assert fail/len(draws)<=exp(-m/(64*L))
        counts['exact tails']+=1


# Two forms of triangle source and some bare contacts.
# The first triangle has two top vertices. In the second both outsiders
# have private pendant neighbours, so the three top points are optimal.
t = frozenset(range(11))
s = frozenset(range(11,20))
edges = set(pairs({0,1,11})) | set(pairs({2,12,13})) | {e(3,12),e(4,13)}
edges.update(e(i,i+9) for i in range(5,11))
for j in range(2):
    check(t,s,edges,j,8)

# Extra contacts across a perfect matching produce competing payments.
t = frozenset(range(10))
s = frozenset(range(10,20))
for j in range(3):
    edges = {e(i,i+10) for i in t}
    for v in s:
        edges.add(e(rng.choice(sorted(t)),v))
    check(t,s,edges,j,8)

# Check the tail bound on a model with repeated coin dependencies.
# With fair draws, disjoint groups use one or two coins each.
for q in (1,2,5,11):
    for groups in (2,8,20,80):
        dist = {0:1.}
        for i in range(groups):
            p = .25 if i%2 else .5
            new = Counter()
            for z,prob in dist.items():
                new[z]+=prob*(1-p)
                new[z+q]+=prob*p
            dist = new
        m = q*groups
        assert sum(v for z,v in dist.items() if 8*z<m)<=exp(-m/(64*q))
        counts['correlated tails']+=1

# Model the geometric layers directly. Test the size estimates and
# permutation avoidance bound, without generating a Ramsey graph.
for m in (4,8,12):
    C = 4096
    for a in range(1,C+1,13):
        low = [i for i in range(m) if 2**i*m*a<=C]
        high = [i for i in range(m) if 2**i*a>=4*m*C]
        if low:
            assert a*(1+sum(2**i for i in low))<=3*C/m
        assert m-len(low)-len(high)<=ceil(log2(4*m*m))+1
        counts['layer estimates']+=1
for n in range(2,21):
    for a in range(n+1):
        for b in range(n+1):
            assert comb(n-a,b)*n**b<=comb(n,b)*(n-a)**b

assert counts['paired exterior'] and counts['paired top']
print(dict(counts))
