"""Test the deterministic skeleton of Obstruction.md with small parameters.

The graph omits the probabilistic separation step. The tested ranks are
sizes of planted traces. No global cap is asserted for these skeletons.
"""
from itertools import combinations, product
from forcing import tree
from Bipartite.example_host import bits, slots, clauses, mate


def verify(n, s, t):
    b = n+s
    adj, col = [], {}

    def fresh(count):
        labels = list(range(len(adj), len(adj)+count))
        adj.extend(set() for _ in labels)
        return labels

    def edge(x, y, colour=-1):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
        col[min(x,y), max(x,y)] = colour

    def sign(x, y):
        return col[min(x,y), max(x,y)]

    v, p = fresh(2)
    shores = [fresh(2) for _ in bits]
    link = sum(shores, [])
    edge(v,p)
    for d in bits:
        for w in shores[d]:
            edge(v,w,d)
    for i,j in product(bits,repeat=2):
        edge(shores[0][i],shores[1][j],1^i^j)
    path = fresh(2*s)
    for i,j in zip(path,path[1:]):
        edge(i,j)
    bulk = [fresh(n) for _ in bits]
    for side in bulk:
        for w, u in zip(link,side):
            edge(w,u)
    # A small fixed bipartite cycle with no common link neighbours.
    for i in range(n):
        for j in (1,2):
            edge(bulk[0][i],bulk[1][(i+j)%n])
    witnesses, fills = [], []
    for a,c in (shores,shores[::-1]):
        # Imported core of Bipartite/Example.md. Use both choices of sign.
        h = {key:x for key,x in zip(product(bits,bits,range(4)),fresh(16))}
        g = dict(zip(clauses,fresh(len(clauses))))
        for (k,i,j), x in h.items():
            edge(x,a[i],k)
            if j < 2:
                edge(x,c[j],i^j)
                if i == 0:
                    edge(x,h[k,1,j],1-k)
            if k == 0:
                edge(x,h[1,1-i,mate(j)])
        for (i,j,k), guard in g.items():
            r,l = h[0,i,j],h[1,i,k]
            edge(r,l,0)
            edge(guard,a[1-i])
            edge(guard,r,1)
            edge(guard,l,0)
        pairs = []
        for u,w in combinations(path,2):
            if w not in adj[u]:
                x,y = fresh(2)
                edge(x,y)
                edge(x,a[0])
                edge(y,a[1])
                edge(x,u)
                edge(y,w)
                pairs.append((x,y))
        f = fresh(b-1-32-len(pairs))
        assert len(f) >= 10
        for i,x in enumerate(f):
            edge(x,a[i%2])
        fills.append(f)
        def plant(k,u):
            return ({u} | set(f) | set(g.values()) |
                    {h[k,i,j] for i,j in slots} |
                    {x if x not in adj[u] else y for x,y in pairs})
        witnesses.append([{u:plant(k,u) for u in path} for k in bits])

    targets = []
    blocked = set()
    pins = [(path[2*j],path[2*((j+1)%s)+1]) for j in range(s)]
    assert all(y not in adj[x] for x,y in pins)
    for side in bulk:
        groups = [(side[i:i+t],False) for i in range(4,n,t)]
        groups += [([side[i],side[i+2]],True) for i in bits]
        for group, designated in groups:
            f = fresh(b-len(group))
            fills.append(f)
            for w,x in zip(link,f):
                edge(w,x)
            pairs = []
            if not designated:
                for l,r in tree(group):
                    x,y = fresh(2)
                    edge(x,y)
                    pairs.append((x,y))
                    for u in l:
                        edge(x,u)
                    for u in r:
                        edge(y,u)
            for i,u in enumerate(f+sum((list(pair) for pair in pairs), [])):
                blocked.add(u)
                for x in pins[i%s]:
                    edge(u,x)
            if designated:
                targets.append((set(group),set(f)|set(group)))
            else:
                for u in group:
                    targets.append(({u}, {u}|set(f)|
                                    {x if x not in adj[u] else y for x,y in pairs}))
    P = set(range(6,len(adj)))
    X = set(path+sum(bulk, []))
    marks = 0
    for (x,y), c in col.items():
        common = adj[x] & adj[y]
        assert bool(common) == (c >= 0)
        for z in common:
            assert not adj[z] & common
            assert {c, sign(z,x), sign(z,y)} == {0,1}
        marks += c >= 0
    checks = removed = 0
    for d,k in product(bits,repeat=2):
        def row(x):
            return {u for u in adj[x] & P if sign(u,x) in (-1,k)}

        def free(labels):
            return not any(row(x) & labels for x in labels)

        a, ap = map(row,shores[d])
        z = P - (a|ap)
        support = X & z
        vrow = set(path[::2]) | (set(bulk[0]) & z)
        yrow = support-vrow
        assert len(vrow) == len(yrow) == b-2
        assert free(vrow) and free(yrow)
        forced = set()
        for x, top in witnesses[d][k].items():
            assert top & z == {x}
            forced.add(x)
        assert forced == set(path)
        for u in blocked:
            assert row(u) & forced & yrow and row(u) & forced & vrow
        for labels, top in targets:
            outside = (top & z) - blocked
            assert outside == labels & z and len(outside) == 1
            forced |= outside
        assert forced == support
        assert not (P-vrow) & vrow  # even the largest allowed K misses V

        K = set(bulk[0]) - z
        choices = [x for x in bulk[1][4:] if not row(x) & K]
        K.update(choices[:2])
        T = {bulk[1][2*d]}
        for f in fills:
            K.update(f[:2])
            T.add(f[2])
        sites = (a,yrow,ap,K,vrow,K,T)
        def triangles(rows):
            assert all(map(free, rows))
            assert all(not rows[i] & rows[j] for i,j in
                       [(0,1),(1,2),(0,4),(2,4),(1,6),(3,4),(4,5),(5,6),(6,3)])
        triangles(sites)
        early = [set(side) | set(path[i::2]) for side in bulk for i in bits]
        early += [top for _,top in targets]
        for i in bits:
            early.extend(witnesses[i][k].values())
        o = fills[d][0]
        assert o in a
        L = {o, fills[1-d][4],bulk[0][4],bulk[1][4]} | {f[4] for f in fills[2:]}
        K1 = {x for f in fills for x in f[5:8]}
        K1.update(bulk[0][5:8]+bulk[1][11:14])
        assert L & (a|ap) == {o}
        triangles((a-{o},L,ap,K1,L,K1,set()))
        for top in early:
            assert len(top) == b and free(top)
            assert top & a and top & ap
            assert top & (vrow|T) and top & support
            assert len(top & K) >= 2 and len(top & (a|ap)) >= 2
            assert top & (a-{o}) and len(top & ((a-{o}) | ap)) >= 2
            assert top & L and len(top & K1) >= 3
            checks += 1
            for x in top:
                near = top-{x}
                assert near & K and near & (a|ap)
                assert near & K1 and near & ((a-{o}) | ap)
                removed += 1
    print('Skeleton n,s,t, vertices, edges, marked, planted top tests, single deletions',
          n,s,t,len(adj),len(col),marks,checks,removed)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for args in [(64,3,12),(81,4,11),(100,5,16),(128,6,19)]:
        verify(*args)
