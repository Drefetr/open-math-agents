"""Local controls only. Plain private pairs are counted symbolically."""
from collections import defaultdict
from itertools import combinations, product

bits = range(2)
links = range(4)
orders = list(product(links, bits))
bare = 2


def check(x):
    if not x:
        raise ValueError("failed control")


def masks():
    sites = 'xyzuvwt'
    edges = 'xy yz zv yt uv vw wt tu'.split()
    ms = [set(t) for n in range(8) for t in combinations(sites, n)
          if not any(set(e) <= set(t) for e in edges)]
    check(set('yv') in ms and set('xvt') in ms)
    check(max(map(len, ms)) == 4)
    for m in ms:
        if m & set('uw'):
            continue
        if len(m) == 2:
            check(m & set('xzv'))
        if len(m) >= 3:
            check(m in [set('xzt'), set('xvt')])
    # Check the conditional matching rule for both V,T, allowing overlap.
    for n in range(1, 6):
        for v in product(range(3), repeat=n):
            for t in product(range(3), repeat=n):
                hit = all(any(x in (a,b) for x,a,b in zip(trace,v,t))
                          for trace in product((1,2), repeat=n))
                check(hit == any({a,b} == {1,2} for a,b in zip(v,t)))
    print('masks', [sum(len(m)==j for m in ms) for j in range(5)],
          'matching rule 1..5 passed')


def guard():
    # h, two helpers, matching edge, two guards in that order.
    legal = 0
    for x in product(bits,repeat=7):
        if any(x[i] and x[j] and x[l] for i,j,l in
               ((0,1,3),(0,2,4),(0,3,4),(5,3,4),(6,3,4))):
            continue
        check(sum(x)<=5)
        legal += 1
    print('guard safe selections',legal,'budget 5')
    # At full capacity in the old core, all guards and one per slot occur.
    uniform = []
    for t in product(bits,repeat=8):
        if any(t[4*i+j]==0 and t[4*(1-i)+(v^1 if v<2 else v)]==1
               for i,j,v in product(bits,range(4),range(4)) if max(j,v)>=2):
            continue
        uniform.append(t)
    check(uniform==[(0,)*8,(1,)*8])
    print('old core full words',len(uniform))


def build(k, cost):
    check(1<=k<=cost)
    adj = []
    def node():
        adj.append({})
        return len(adj)-1

    def edge(x, y, s=bare):
        check(x != y and y not in adj[x])
        adj[x][y] = adj[y][x] = s

    def at(i, s=bare):
        x = node()
        edge(i,x,s)
        return x

    def see(x, y, s):
        return adj[x].get(y) in (s,bare)

    def ind(X, s):
        return all(not see(x,y,s) for x in X for y in adj[x] if y in X)

    for i in links:
        node()
    r,p = node(),node()
    edge(r,p)
    for i in links:
        edge(r,i,i//2)
    for i,j in product(bits, repeat=2):
        edge(i,j+2,1^i^j)
    q = (node(),node())
    edge(*q)
    K = {o:set() for o in orders}
    def common(i,x):
        for u in (i,i^1):
            for s in bits:
                K[u,s].add(x)

    for a in (0,2):
        c = 2-a
        for copy in bits:
            h = {}
            for t,i,j in product(bits,bits,range(4)):
                x = h[t,i,j] = at(a+i,t)
                K[a,t].add(x)
                K[a+1,t].add(x)
                if j < 2:
                    edge(x,c+j,i^j)
                    twin = at(c+1-j)
                    edge(x,twin)
                    for l,s in product(bits,bits):
                        K[c+l,s].add(x if l==j and s==i^j else twin)
            for t,j in product(bits,bits):
                edge(h[t,0,j],h[t,1,j],1-t)
            for i,j in product(bits,range(4)):
                edge(h[0,i,j],h[1,1-i,j^1 if j<2 else j])
                for z in range(4):
                    if max(j,z) >= 2:
                        g = at(a+1-i)
                        common(a,g)
                        edge(h[0,i,j],h[1,i,z],0)
                        edge(g,h[0,i,j],1)
                        edge(g,h[1,i,z],0)

    D = 4*k+1
    d,helpers = {},{}
    for i in links:
        for j in range(D):
            g = at(i^1)
            common(i,g)
            for s in bits:
                x = d[i,j,s] = at(i,s)
                edge(g,x,1-s)
                K[i,s].add(x)
                K[i^1,s].add(x)
            edge(d[i,j,0], d[i,j,1],0)
    index = {x:j for (_,j,_),x in d.items()}
    for i,s in orders:
        for x,t in adj[i].items():
            if x >= 6 and t == 1-s:
                l = [(index.get(x,-1)+j+1)%D for j in range(2*k)]
                helpers[i,x] = [d[i,j,s] for j in l]
                for y in helpers[i,x]:
                    edge(x,y,s)

    def targets(i,s):
        return sorted(K[i,s] & adj[i^1].keys()) + list(q)

    def support(i):
        return {x for l in (i,i^1) for x in adj[l] if x>=6} | set(q)

    def charges(i,s,a,top):
        for x in sorted((adj[a].keys() & top) - set(q)):
            case = 1 if adj[a][x]==1-s else 2 if x in adj[i] else 3
            yield x,case

    need = set()
    for i,s in orders:
        top = support(i)
        for a in targets(i,s):
            for x,c in charges(i,s,a,top):
                if c == 3:
                    check(adj[i^1][x]==1-s)
                    need.add((i,s,x))
    for i,s,x in sorted(need):
        helpers[i,x] = [at(i) for _ in range(2*k)]
        for w in helpers[i,x]:
            common(i,w)
            edge(w,x,s)

    # Repeat j by cycling. Both signs share the primary targets.
    single = {(i,s):targets(i,s) for i,s in orders}
    spec = {}
    for i,s in orders:
        top = support(i)
        for a in single[i,s]:
            spec[i,s,a] = list(charges(i,s,a,top))
    groups = {}
    for i in links:
        groups[i,None,'P'] = []
    for i,s in orders:
        for a in single[i,s] + list('abc'):
            groups[i,s,a] = []
    buckets = {(i,z):set() for i in links for z in 'abc'}
    primary = {i:set() for i in links}
    markers = {}
    for i,j in product(links,range(k)):
        x = markers[i,j] = at(i)
        buckets[i,'a'].add(x)
        common(i,x)

    counts = defaultdict(int)
    for (i,s,a),lst in groups.items():
        for u in range(cost):
            j = u%k
            core = {markers[i,j]}
            pairs = []
            if a in q:
                core.add(next(x for x in q if x!=a))
            b = (i & 2)^2
            e = (at(b),at(b+1))
            edge(*e)
            pairs.append(e)
            for z,t in product(bits,bits):
                K[b+z,t].add(e[z])
            for x,c in spec.get((i,s,a),()):
                counts[c] += 1
                if c == 1:
                    y = (node(),node())
                    for f in y:
                        edge(a,f,s)
                        edge(x,f,s)
                else:
                    check(not see(i,x,s))
                    y = helpers[i,x][2*j:2*j+2]
                    check(all(adj[x][v]==s for v in y))
                z = (node(),node())
                edge(*z,s)
                pairs.append(z)
                for l in bits:
                    check(y[l] not in core)
                    core.add(y[l])
                    edge(x,z[l],1-s)
                    edge(y[l],z[l],1-s)
                    g = at(i)
                    common(i,g)
                    buckets[i,'a'].add(g)
                    core.add(g)
                    for v in z:
                        edge(g,v,1-s)
            S = []
            for z in 'abc':
                for _ in range(2):
                    v = at(i)
                    common(i,v)
                    S.append(v)
                    buckets[i,z].add(v)
            core.update(S)
            edge(p,S[0])
            f = node()
            core.add(f)
            lst.append((core,pairs,S,f))
    # Equalize top sizes by harmless private pool padding.
    size = max(map(len,K.values())) + 16
    for i in links:
        for _ in range(4 if i%2==0 else size-len(K[i,0])):
            x = at(i)
            common(i,x)
            primary[i].add(x)
    b = size+1

    def block(i,a):
        if a=='P':
            return primary[i^1]
        return buckets[i^1,a] if type(a)==str else {a}

    for (i,s,a),lst in groups.items():
        for _,_,_,f in lst:
            for x in block(i,a):
                edge(f,x)

    # Recompute every marking, split and K4 exclusion from adjacency.
    triangles = edges = 0
    for x,L in enumerate(adj):
        for y,t in L.items():
            if x >= y:
                continue
            edges += 1
            meet = L.keys() & adj[y].keys()
            check(bool(meet)==(t!=bare))
            for z in meet:
                if y<z:
                    triangles += 1
                    check({t,L[z],adj[y][z]}=={0,1})
                check(meet.isdisjoint(adj[z]))

    # Independent signed witnesses. Missing plain pairs are isolated in P.
    for i,s in orders:
        A = {x for x in adj[i^1] if x>=6 and see(i^1,x,s)}
        Aprime = {x for x in adj[i] if x>=6 and see(i,x,s)}
        chosen = K[i,s]
        check(len(chosen)==b-1 and Aprime<=chosen<=A|Aprime)
        check(all(ind(chosen|{x},s) for x in q))
        check(A.isdisjoint(Aprime))
        check(A & chosen == (set(single[i,s])-set(q)) | primary[i^1] |
              set.union(*(buckets[i^1,z] for z in 'abc')))
        for a in single[i,s] + list('Pabc'):
            B = block(i,a)
            prev = []
            for core,pairs,S,f in groups[i,None if a=='P' else s,a]:
                check(all(x in Aprime or all(see(x,y,s) for y in B) for x in core))
                mates = {u:v for l,h in pairs for u,v in ((l,h),(h,l))}
                X = core | mates.keys()
                check(len(X)==len(core)+2*len(pairs))
                check(all(see(x,y,s) for x,y in pairs))
                check(len(core)+len(pairs)<b-1 and not A & X)
                check(all(not see(x,y,s) or mates.get(x)==y
                          for x in X for y in adj[x] if y in X))
                check(X & adj[p].keys()=={S[0]})
                if len(prev)<k:
                    check(all((X & old)<=set(q) for old in prev))
                prev.append(X)
        # Check the row choices and the specified hits before separation.
        v = {min(primary[i^1])}
        urow,tr = set(),set()
        for (l,t,a),lst in groups.items():
            for _,_,S,f in lst:
                urow.update(S[-3:])
                if l//2!=i//2:
                    v.add(S[1])
                elif l==i and a=='P':
                    tr.add(S[0])
                else:
                    v.add(f)
        check(len(tr)==cost and tr<=adj[p].keys())
        # For the excepted target check all primary cores, including
        # the private witnesses when any one contact is suppressed.
        small = {markers[i,j] for j in range(k)}
        for j,(core,pairs,S,f) in enumerate(groups[i,None,'P']):
            check(not v & core)
            check(all(not (v & {x,y}) for x,y in pairs))
            check(core & tr == {S[0]})
            check(core & small == {markers[i,j%k]})
        for trow in (tr,small):
            check(all(ind(L,s) for L in (urow,v,trow)))
            check(not (v & Aprime or (v|trow) & urow))
            vt = v | trow
            for lst in groups.values():
                for core,_,S,f in lst:
                    check(vt & (set(S)|{f}|(core & set(markers.values()))))
    print('k,d',k,cost,'target lists',len(groups),'families',cost*len(groups),
          'charges',*(counts[j] for j in (1,2,3)))
    print('skeleton vertices, edges, triangles, b',len(adj),edges,triangles,b)


if __name__ == '__main__':
    masks()
    guard()
    for k,d in ((1,1),(1,2),(2,2),(2,3)):
        build(k,d)
