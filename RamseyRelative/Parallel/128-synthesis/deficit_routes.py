"""Finite checks for DeficitRoutes. Standard library only."""
from functools import lru_cache
from itertools import combinations
from random import Random


def subs(s):
    return [frozenset(a) for k in range(len(s)+1) for a in combinations(s,k)]


def partitions(s):
    if not s:
        yield ()
        return
    x = min(s)
    for p in partitions(s-{x}):
        yield p+({x},)
        for j in range(len(p)):
            yield p[:j]+(p[j]|{x},)+p[j+1:]


def test(rng):
    labels, steps = set(range(3)), set(range(3))
    h = [rng.randrange(3) for i in labels]
    colors = [(rng.choice(subs(labels)[1:]),rng.choice(subs(steps)))
              for _ in range(rng.randrange(2,7))]
    reps = rng.choice([d for d in subs(labels) if all(len(s&d)<=1 for s,a in colors)])
    demand = tuple(h[i]+int(i in reps) for i in range(3))

    @lru_cache(None)
    def fan(i,left,need):
        if i==len(colors):
            return sum(need)
        ans = fan(i+1,left,need)
        s,a = colors[i]
        for u in a&left:
            for j in s:
                if need[j]:
                    nxt = list(need)
                    nxt[j] -= 1
                    ans = min(ans,fan(i+1,left-{u},tuple(nxt)))
        return ans

    fan_cut = 0
    for z in subs(steps):
        cut = 0
        for u in subs(labels):
            cost = sum(bool(s&u and a-z) for s,a in colors)
            fan_cut = max(fan_cut,sum(demand[i] for i in u)-cost-len(z))
            for b in subs(u):
                for blocks in partitions(b):
                    q = sum(bool(s&u and a-z) or any(s&w and s-w for w in blocks)
                            for s,a in colors)
                    cut = max(cut,len(blocks)+sum(h[i] for i in u)-q)

        @lru_cache(None)
        def relaxed(i,comp,need):
            if i==len(colors):
                return len(set(comp))-1+sum(need)
            ans = relaxed(i+1,comp,need)
            s,a = colors[i]
            pairs = list(combinations(s,2))
            if a-z:
                for j in s:
                    pairs.append((j,3))
                    if need[j]:
                        nxt = list(need)
                        nxt[j] -= 1
                        ans = min(ans,relaxed(i+1,comp,tuple(nxt)))
            for j,k in pairs:
                x,y = comp[j],comp[k]
                if x!=y:
                    merged = tuple(x if v==y else v for v in comp)
                    ans = min(ans,relaxed(i+1,merged,need))
            return ans
        assert relaxed(0,tuple(range(4)),tuple(h))==cut
    assert fan(0,frozenset(steps),demand)==fan_cut


def rank(adj,ground,force=()):
    assert all(not adj[x]&set(force) for x in force)
    @lru_cache(None)
    def best(s):
        if not s:
            return 0
        comp = {min(s)}
        while True:
            new = comp | (set().union(*(adj[x] for x in comp))&s)
            if new==comp:
                break
            comp = new
        if comp!=s:
            return best(frozenset(comp))+best(s-comp)
        x = max(sorted(s),key=lambda i:len(adj[i]&s))
        return max(best(s-{x}),1+best(s-{x}-adj[x]))
    return len(force)+best(frozenset(ground)-set(force)-set().union(*(adj[x] for x in force)))


def control(t):
    adj = {}
    def node():
        i = len(adj)
        adj[i] = set()
        return i
    def join(i,j):
        adj[i].add(j)
        adj[j].add(i)
    def path(seq):
        for i,j in zip(seq,seq[1:]):
            join(i,j)
    o,x,z = node(),node(),node()
    for i in [o,x,z]:
        join(i,node())
    for i in [x,z]:
        for _ in range(t-1):
            path([o]+[node() for _ in range(4)]+[i])
    drop = set()
    for _ in range(t):
        g,u,v = node(),node(),node()
        drop.add(g)
        path([o,g,u,x])
        path([g,v,z])
        for i in [g,u,v]:
            join(i,node())
    old = set(adj)
    c = 7*t-1
    assert rank(adj,old)==c
    for b in subs({x,z}):
        assert rank(adj,old,b|{o})==c-(t-1)*len(b)
    assert rank(adj,old-adj[o]-{o})==c-1
    rem = old-drop
    for v in rem:
        assert rank(adj,rem,{v})==c
    rows = {i:(adj[o]|adj[i])-drop for i in (x,z)}
    for i,j in ((x,z),(z,x)):
        join(o,i)
        for k in range(t):
            a = node()
            for u in rows[i]:
                join(a,u)
            if k==0:
                join(a,j)
    out = set(adj)-drop
    assert not any(adj[i]&adj[j]&out for i in out for j in adj[i]&out)
    assert len(out)==len(old)+t
    assert rank(adj,out)==c


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(100):
        test(rng)
    for t in (2,3,5,8):
        control(t)
    print("100 cut/packing comparisons and four full graph constructions passed.")
