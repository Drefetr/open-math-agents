"""Small structural regressions for PlantedLayers. No Ramsey tables."""
from collections import Counter
from itertools import combinations, product
from random import Random
from record_splits import conflicts, pairs, e, safe, subsets

rng = Random(151)
counts = Counter()


def check(blocks):
    V = frozenset().union(*(q for block in blocks for q in block))
    layer = {x:i for i,b in enumerate(blocks) for q in b for x in q}
    H = {(x,i):rng.choice(b) for x in V for i,b in enumerate(blocks)
         if i!=layer[x]}
    internal = {e(x,y) for b in blocks for a,c in combinations(b,2)
                for x in a for y in c}
    Q = set()
    options = [(x,y) for x,y in combinations(V,2) if layer[x]!=layer[y]
               and x in H[y,layer[x]] and y in H[x,layer[y]]]
    rng.shuffle(options)
    for x,y in options:
        if not any(e(x,z) in Q and e(y,z) in Q for z in V-{x,y}):
            Q.add(e(x,y))
    f = conflicts(V,internal|Q)
    assert f==Q|{frozenset(w) for b in blocks for w in product(*b)}
    good = [s for s in subsets(V) if safe(s,f)]
    cap = max(map(len,good))
    for t in good:
        if len(t)!=cap:
            continue
        choices = []
        for small,a,b in blocks:
            for v in small:
                choices.append([{e(v,x) for x in side} for side in (a,b)
                                if v not in t or not side&t])
                assert choices[-1]
        for selected in product(*choices):
            out = Q.union(*selected)
            assert conflicts(V,out)==out and safe(t,out)
            assert all(not safe(c,out) for c in f)
            assert all(safe(a|b,out) for _,a,b in blocks)
            counts['outputs']+=1
        counts['prescribed maxima']+=1
    counts['cross edges']+=len(Q)


for _ in range(16):
    check([(frozenset({i}),frozenset({i+1,i+2}),frozenset({i+3,i+4}))
           for i in (0,5)])
check([(frozenset({0,1}),frozenset({2,3}),frozenset({4,5}))])

# Verify the deterministic concentration rule on layer loads, including
# dispersed sets of total size exactly 3s.
for s in range(1,5):
    for loads in product(range(s+2),repeat=5):
        if sum(loads)<3*s or sum(loads)-max(loads)<s:
            continue
        if max(loads)>=s:
            k = max(loads)
        else:
            k = 0
            for a in loads:
                if k>=s:
                    break
                k+=a
        assert s<=k<=sum(loads)-s
        counts['layer splits']+=1

# Two families of bare units, each missing only a matching.
for n in range(4,23):
    for cut in range(2,n-1):
        A,B,S = set(range(cut)),set(range(cut,n)),set(range(n))
        used = 0
        while min(len(A),len(B))>=2 and len(S)>2:
            x = S.pop()
            a,b = min(A-{x}),min(B-{x})
            A.remove(a)
            B.remove(b)
            used+=1
        assert used>=min(cut-1,n-cut-1,n-2)
        counts['unit triples']+=used

# Cyclic variant. Each vertex stands for one independent part.
for k in (6,9):
    v = frozenset(range(3*k))
    hosts = {i:{i,(i+1)%k} for i in range(k)}
    big = {j:(3*j+1,3*j+2) for j in range(k)}
    fixed = {e(*big[j]) for j in range(k)}
    fixed.update(e(3*i,x) for i in hosts for j in hosts[i] for x in big[j])
    triangles = {frozenset((3*i,*big[j])) for i in hosts for j in hosts[i]}
    assert conflicts(v,fixed)==triangles
    for _ in range(100):
        sel = {}
        for x in v:
            draw = [rng.randrange(3) for i in range(k)]
            sel[x] = {3*i+p for i,p in enumerate(draw) if p or not draw[(i+1)%k]}
            assert safe(sel[x],fixed)
        q = set()
        for x,y in combinations(v,2):
            diff = abs(x//3-y//3)
            if min(diff,k-diff)<=2 or x not in sel[y] or y not in sel[x]:
                continue
            if not any(e(x,z) in q and e(y,z) in q for z in v-{x,y}):
                q.add(e(x,y))
        assert conflicts(v,fixed|q)==triangles|q
        counts['cyclic bare contacts']+=len(q)
        target = set()
        order = sorted(v)
        rng.shuffle(order)
        for x in order:
            if safe(target|{x},triangles|q):
                target.add(x)
        out = q.copy()
        for i in hosts:
            for j in hosts[i]:
                out.add(next(e(3*i,x) for x in big[j] if not e(3*i,x)<=target))
        assert conflicts(v,out)==out and safe(target,out)
        assert all(not safe(c,out) for c in triangles)
        counts['cyclic reductions']+=1

assert min(counts.values())>0
print(dict(counts))
