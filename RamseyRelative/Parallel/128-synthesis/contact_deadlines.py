"""Direct finite tests of ContactDeadlines, using frozen original cliques."""
from collections import Counter
from random import Random
from record_splits import conflicts, pairs, rank, safe, subsets

rng = Random(151)
count = Counter()


def run(v, g, bad, piv, cap, price=None):
    w = v-piv
    t = len(piv)
    lists = {i:set() for i in piv}
    for q in bad:
        if q&piv:
            lists[rng.choice(sorted(q&piv))].add(q-piv)
            count['two pivots'] += len(q&piv)==2

    def ans(s):
        return {i for i in piv if safe(s,lists[i])}

    data = [s for s in subsets(w) if safe(s,bad)]
    for s in data:
        assert safe(s|ans(s),bad) and len(ans(s))<=cap-len(s)

    chain = [w]
    y = frozenset()
    lam = price or rng.randint(2,5)
    for f in range(1,t):
        def valid(d,z):
            return all(len(ans(s&d))<=cap-len(s)+f for s in data if not s&z)

        d,y = min(((a,y|b) for a in subsets(chain[-1])
                   for b in subsets(w-y-a) if valid(a,y|b)),
                  key=lambda p:len(p[0])+lam*len(p[1]))
        if price and f==1:
            assert y=={8} and not d
        if t==cap:
            for a in subsets(w):
                assert valid(a,set())==(rank(w-a,bad)<=f)
            count['collapse']+=1
        chain.append(d)
        count['levels']+=1
        count['deleted']+=bool(y)
        for u in subsets(d)[1:]:
            order = sorted(u)
            rng.shuffle(order)
            taken = set()
            packing = []
            for x in order:
                r = d-set(order[:order.index(x)])
                choices = [s for s in data if not s&(y|taken)
                           and len(ans(s&(r-{x})))>cap-len(s)+f]
                if not choices:
                    continue
                s = max(choices,key=len)
                b = ans(s&(r-{x}))
                assert x in s and len(b)==cap-len(s)+f+1
                assert len(ans(s&r))<len(b)
                count['multiple release']+=len(b)-len(ans(s&r))>1
                count['retained match']+=bool(piv-b)
                taken.update(s)
                packing.append((s,b,r-{x}))

                def loss(z):
                    for level,a in enumerate(chain):
                        if z not in a:
                            return level
                    return t+order.index(z) if z in u else 3*t

                adj = {}
                for i in piv:
                    if i in b:
                        adj[i] = {min(q,key=lambda z:(loss(z),z))
                                  for q in lists[i] if q<=s}
                    else:
                        adj[i] = {rng.choice(sorted(q)) for q in lists[i]
                                  if q<=s&(r-{x})}

                def check(todo,used,outer):
                    if not todo:
                        return (len(outer)==f+1 and x in outer and
                                len(used)==t-cap+len(s) and
                                all(len(used-a)<=j for j,a in enumerate(chain)))
                    i = min(todo)
                    if i in b and check(todo-{i},used,outer):
                        return True
                    return any(check(todo-{i},used|{z},outer|({z} if i in b else set()))
                               for z in adj[i]-used)

                assert check(piv,set(),set())
                count['witnesses']+=1
            assert lam*len(taken)>=len(u)
            h = set().union(*(s&(d-a) for s,b,a in packing))
            for s,b,a in packing:
                assert s&(d-h)==s&a
                assert ans(s&(d-h))==b and safe((s&a)|b,bad)
                assert len(s&a)+len(b)>=t
            count['multiple witnesses']+=len(packing)>1


for _ in range(180):
    v = frozenset(range(rng.randint(6,10)))
    g = {xy for xy in pairs(v) if rng.random()<.34}
    try:
        bad = conflicts(v,g)
    except AssertionError:
        continue
    cap = rank(v,bad)
    options = [p for p in subsets(v) if 2<=len(p)<=5 and safe(p,bad)]
    run(v,g,bad,rng.choice(options),cap)

for size in range(3,6):
    v = frozenset(range(2*size))
    g = {frozenset((z,z+size)) for z in range(size)}
    run(v,g,conflicts(v,g),frozenset(range(size)),size)

v = frozenset(range(9))
g = {frozenset((z,z+4)) for z in range(4)}
g.update(frozenset((i,j)) for i in (4,5) for j in (6,7))
bad = conflicts(v,g)
assert rank(v,bad)==5
run(v,g,bad,frozenset(range(4)),5,1.5)

assert all(count[k] for k in ('multiple witnesses','retained match','two pivots','collapse','deleted'))
print(dict(count))
