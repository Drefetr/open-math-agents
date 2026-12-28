"""Explicit signed hosts for Demands.md. No enumeration of large Ramsey graphs."""
from example import R, B, p, v, g, link, guard, fixed, extra, mask, graph, vertices, independent, simple_tf


def verify(near):
    # The small part has both switch diagonals. Signed edges given by colour.
    bare = list(fixed)+list(extra)
    marked = [[(v,w) for w in shore] for shore in (R,B)]
    top = list(guard)
    mates = {}
    blocks = []
    n = 14
    def pair():
        nonlocal n
        i = n
        n += 2
        top.append(i)
        blocks.append((i,i+1))
        bare.extend([(p,i),(i,i+1)])
        mates[i+1] = i
        return i+1
    events = {}
    centres = {}
    for a,c in link:
        k = int(a-2==c-4)
        marked[k].append((a,c))
        x = pair()
        centres[a,c]=x
        for w in (a,c):
            y = pair()
            marked[1-k].append((w,x))
            marked[k].extend([(w,y),(x,y)])
            t = n
            n += 1
            events[t] = (w,x,y,k)
            bare.extend([(t,g(w)),(t,mates[x]),(t,mates[y])])
            if near:
                bare.append((t,g(w^1)))
    constraints = {}
    for t in events:
        for u in [p,10,11,12,13]+[j for j in events if j<t]:
            # One end must see p, the other t. For u=p the first edge already exists.
            right = pair()
            if u!=p:
                bare.append((right-1,u))
            bare.append((t,right))
            constraints[t,u] = (right-1,right)
    # When an event is used, the default left end of every constraint
    # is fine unless the event is itself u.
    G = graph(n,bare+marked[0]+marked[1])
    H = [graph(n,bare+m) for m in marked]
    assert len(set(tuple(sorted(e)) for e in bare))==len(bare)
    assert all(simple_tf(h) for h in H)
    assert all(G[j]==H[0][j]|H[1][j] for j in range(n))
    assert all(not G[i]&G[j] for i,j in bare)
    assert all(G[i]&G[j] for m in marked for i,j in m)
    assert all(independent(G,G[i]&G[j]) for i,j in bare+marked[0]+marked[1])
    b = len(top)
    Pmask = (1<<n)-64
    assert G[p]==mask(top)|1
    assert all(independent(h,mask(top)|1) for h in H)
    assert all(independent(h,mask(top)) for h in H)
    protected=[(mask(top),0,0)]
    for a,c in link:
        old = 10+2*(a-2)+c-4
        S = mask(top) ^ (1<<g(a)) ^ (1<<g(c)) ^ (1<<old)
        for (t,u),(l,r) in constraints.items():
            if u == old:
                S ^= (1<<l) | (1<<r)
        protected.append((S,0,1))
        for h in H:
            assert S.bit_count()==b-1 and independent(h,S)
            assert not S & (h[a]|h[c])
    realised = set()
    for t,(w,x,y,k) in events.items():
        I = set(top)
        I.remove(g(w))
        if near:
            I.remove(g(w^1))
        I.add(t)
        for q in (x,y):
            I.remove(mates[q])
            I.add(q)
        for (other,u),(l,r) in constraints.items():
            if t==u:
                I.remove(l)
                I.add(r)
        s=mask(I)
        h=H[1-k]
        assert len(I)==b-int(near) and not s&63
        assert independent(h,s) and not independent(H[k],s)
        opposite = next(z for e in link if centres[e]==x for z in e if z!=w)
        assert h[w]&h[opposite]&Pmask==1<<x
        assert h[w]&s==1<<x
        if near:
            assert not h[w^1]&s
        assert G[opposite]>>y&1==0 and H[k][y]&(1<<x|1<<w)==(1<<x|1<<w)
        realised.add((w,opposite))
        protected.append((s,1-k,int(near)))
    assert len(realised)==8
    # Exact compressed verification over selected old vertices and events.
    # Bare pairs contribute at most one each. A conflict between an event
    # and p, a switch or a second event empties its private pair. In a
    # triangle w,x,y with t,w selected, at least one of x,y's pairs is
    # empty. We need credit for only one such triangle, so no double count.
    basegraph = graph(14,fixed+extra)
    checks = 0
    for s in range(1<<14):
        if not independent(basegraph,s):
            continue
        if s&1 and s&mask(R) and s&mask(B):
            continue
        for q in range(1<<len(events)):
            chosen = [t for i,t in enumerate(events) if q>>i&1]
            if any(G[t]&s for t in chosen):
                continue
            m = len(chosen)
            off = m*(m-1)//2 + m*(s&mask([p,10,11,12,13])).bit_count()
            off += any(s>>events[t][0]&1 for t in chosen)
            score=s.bit_count()+m+len(blocks)-off
            assert score<=b+1
            if near and not s&63 and score>=b:
                assert not m and s==mask(guard)
            if score==b+1 and not s&1:
                for h in H:
                    if independent(h,s):
                        assert s&mask(R) and s&mask(B)
            checks+=1
    print('Near variant, order, cap, forced directed demands, compressed safety cases:',
          near,n,b+1,len(realised),checks)
    # One common neighbour per designated trace.
    shields=[pair() for _ in protected]
    added=mask([mates[z] for z in shields])
    for z,(s,i,loss) in zip(shields,protected):
        for q in vertices(s):
            (marked[i] if G[q]&s else bare).append((q,z))
        bare.extend((z,mates[q]) for q in shields if q!=z)
    sup=graph(n,bare+marked[0]+marked[1])
    sides=[graph(n,bare+m) for m in marked]
    assert all(simple_tf(h) for h in sides)
    assert all(not sup[i]&sup[j] for i,j in bare)
    assert all(sup[i]&sup[j] for m in marked for i,j in m)
    assert all(independent(sup,sup[i]&sup[j]) for i,j in bare+marked[0]+marked[1])
    assert sup[p]==mask(top)|1
    for z,(s,i,loss) in zip(shields,protected):
        assert (s|added).bit_count()==len(top)-loss
        for k in ([i] if any(G[q]&s for q in vertices(s)) else [0,1]):
            assert independent(sides[k],s|added)
            assert (s|added)&~sides[k][z]==0
    print('Protected order, cap, preserved traces:',n,len(top)+1,len(protected))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    verify(False)
    verify(True)
