"""Direct frozen-clique and directed-ball checks, with no Ramsey tables."""
from collections import Counter
from random import Random
from record_splits import conflicts, pairs, safe, subsets

rng = Random(151)
counts = Counter()


def graph(variables, clauses):
    g = {(v, b): set() for v in variables for b in (0, 1)}
    for q, b in clauses:
        for v in q:
            w = next(iter(q-{v}), v)
            g[v, b].add((w, 1-b))
    return g


def opposite(x):
    v,b = x
    return v,1-b


def ball(g,u,r):
    d = {u}
    for _ in range(r):
        d |= set().union(*(g[x] for x in d))
    return d


def solve(s,clauses,r,c):
    # Return None iff a short contradiction exists. Otherwise construct
    # the deletion and assignment, testing them on all original clauses.
    keep = set(s)
    values = {}
    dropped = set()
    while keep:
        g = graph(keep,[(q,b) for q,b in clauses if q<=keep])
        free = [u for u in g if opposite(u) not in ball(g,u,2*r)]
        if len({u[0] for u in free})<len(keep):
            assert keep==set(s)
            return None
        u = rng.choice(free)
        a = {u}
        for j in range(r):
            nxt = a | set().union(*(g[x] for x in a))
            assert not any(opposite(x) in nxt for x in nxt)
            if len(nxt)**r <= c*len(a)**r:
                break
            a = nxt
        else:
            raise AssertionError('growth')
        values.update(a)
        dropped.update(v for v,b in nxt-a)
        keep -= {v for v,b in nxt}
    assert len(values)**r*c >= len(s)**r
    assert all(q&dropped or any(values[v]!=b for v in q) for q,b in clauses)
    counts['frontier deletions']+=len(dropped)
    return values


def experiment(t,s,bad,a):
    b = t-a
    c = len(t)
    for z in subsets(t|s):
        if len(z)>2:
            continue
        y = s-z
        cs = [(f&y,j) for j,h in enumerate((a-z,b-z))
              for f in bad if f<=h|y]
        possible = any(safe((a-z)|u,bad) and safe((b-z)|(y-u),bad)
                       for u in subsets(y))
        for r in (1,2,2*c+1):
            result = solve(y,cs,r,c)
            if r>2*c:
                assert (result is not None)==possible
            if result is None:
                # An incoming arc at a literal and the continuing arc
                # prohibit opposite values of the shared variable.
                arcs = graph(y,cs)
                for u in arcs:
                    for mid in arcs[u]:
                        if not arcs[mid]:
                            continue
                        x,j = mid
                        for k,h in enumerate((a-z,b-z)):
                            assert any(x in f and f&h and f<=h|y for f in bad)
                        counts['opposite contacts']+=1
                counts['short contradictions']+=1
                continue
            out = [(h-z)|{v for v,x in result.items() if x==j}
                   for j,h in enumerate((a,b))]
            assert all(safe(o,bad) for o in out)
            assert 2*max(map(len,out))>=c-len(z&t)+len(result)
            counts['assignments']+=1


for _ in range(75):
    v = frozenset(range(8))
    edges = {p for p in pairs(v) if rng.random()<.40}
    try:
        bad = conflicts(v,edges)
    except AssertionError:
        continue
    ss = [x for x in subsets(v) if safe(x,bad)]
    t = max(ss,key=len)
    s = max((x for x in ss if not x&t),key=len)
    a = frozenset(rng.sample(sorted(t),len(t)//2))
    counts['triangle sources']+=sum(len(f)==3 and f<=s|h
                                    for h in (a,t-a) for f in bad)
    experiment(t,s,bad,a)

for c in range(2,6):
    t = frozenset(range(c))
    s = frozenset(range(c,2*c))
    a = frozenset(range(c//2))
    bad = conflicts(t|s,{p for p in pairs(t|s) if p&s and p&t})
    price = min(len(z) for z in subsets(t|s)
                if not (a-z and t-a-z and s-z))
    assert price==len(a)
    experiment(t,s,bad,a)

# Long alternating binary chain with incompatible end units.
s = frozenset(range(21))
cs = [(frozenset((i,i+1)),i%2) for i in range(20)]
cs += [(frozenset((0,)),1),(frozenset((20,)),0)]
assert solve(s,cs,2,len(s)) is not None
assert solve(s,cs,50,len(s)) is None
assert all(counts[k]>0 for k in ('triangle sources','short contradictions',
                                 'assignments','frontier deletions'))
# Exercise adaptive merges on complete bipartite layers. Each step
# consumes the two unit sources and charges both endpoints for reuse.
for c in (67,128,257):
    parts = [{i} for i in range(c)]
    loads = Counter()
    while 4*max(map(len,parts))<=3*c:
        parts.sort(key=len,reverse=True)
        cut = 1
        while 4*sum(map(len,parts[:cut]))<c:
            cut+=1
        a = set().union(*parts[:cut])
        assert c<=4*len(a)<=3*c
        i = min(a,key=lambda x:loads[x])
        j = min(set(range(c))-a,key=lambda x:loads[x])
        assert max(loads[i],loads[j])<=8
        loads.update((i,j))
        left,right = [p for p in parts if i in p or j in p]
        parts.remove(left)
        parts.remove(right)
        parts.append(left|right)
        counts['tree edges']+=1
print(dict(counts))
