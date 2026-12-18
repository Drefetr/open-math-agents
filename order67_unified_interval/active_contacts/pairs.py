"""Audit the ordered class-pair identities separately from the price proof."""
from itertools import combinations, product
from collections import Counter


def accounting(adj, group):
    n = len(adj)
    classes = range(5)
    assert all(x in classes for x in group) and len(group) == n
    assert all(v not in adj[v] and all(v in adj[u] for u in adj[v]) for v in range(n))
    bare = [{u for u in adj[v] if adj[u].isdisjoint(adj[v])} for v in range(n)]
    count = Counter(group)
    eb, em, raw = Counter(), Counter(), Counter()
    closed, iso, clip, val, outsiders = (Counter() for _ in range(5))
    for y in range(n):
        p = Counter(group[u] for u in bare[y])
        q = Counter(group[u] for u in adj[y]-bare[y])
        for i in classes:
            eb[group[y],i] += p[i]
            em[group[y],i] += q[i]
        for i,j in product(classes, repeat=2):
            raw[i,j] += (2*p[i]*(p[j]-(i==j)) + 2*q[i]*p[j]
                         + q[i]*(q[j]-(i==j)))
        for u,v in combinations(adj[y],2):
            if u in adj[v]:
                closed[group[u],group[v]] += 1
                closed[group[v],group[u]] += 1
    # Independently compute lambda by the common-neighbour definition.
    for v,x in product(range(n), repeat=2):
        if v == x or x in adj[v]:
            continue
        t = group[v],group[x]
        outsiders[t] += 1
        common = adj[v]&adj[x]
        b = len(common & bare[x])
        u = sum(bool(adj[z]&common) for z in common)
        isolated = common-bare[v]-bare[x]
        iso[t] += sum(not (adj[z]&common) for z in isolated)
        clip[t] += max(0, 2*b+u-4)
        val[t] += min(4, 2*b+u)
    for i,j in product(classes, repeat=2):
        assert eb[i,j] == eb[j,i] and em[i,j] == em[j,i]
        assert outsiders[i,j] == count[i]*(count[j]-(i==j))-eb[i,j]-em[i,j]
        assert raw[i,j] == closed[i,j]+iso[i,j]+clip[i,j]+val[i,j]
        assert val[i,j] <= 4*outsiders[i,j]
    return tuple(sum(c.values()) for c in (closed,iso,clip,val))


def audit():
    def make(n, edges):
        g = [set() for _ in range(n)]
        for v,w in edges:
            g[v].add(w)
            g[w].add(v)
        return g
    tested = 0
    positive = set()
    for mask in range(1<<10):
        g = make(5, [e for j,e in enumerate(combinations(range(5),2)) if mask>>j & 1])
        if any(all(x in g[y] for x,y in combinations(s,2)) for s in combinations(range(5),4)):
            continue
        for partition in ([0,1,2,3,4],[0,0,0,1,1],[2,2,3,4,4]):
            quantities = accounting(g, partition)
            positive.update(j for j,x in enumerate(quantities) if x)
        tested += 1
    assert tested == 958 and len(positive) == 4
    print('Verified 25 ordered identities on', tested, 'graphs and three partitions')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    audit()
