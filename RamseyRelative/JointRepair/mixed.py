"""Exact host and output checks for Twenty.md. Run with assertions enabled."""
from itertools import combinations
from functools import lru_cache

from bare import GUARD, OPPOSITE
from check import edge, independent, members, safe, subsets
from witnesses import mask, audit, make

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def price(g, end1, end2, cover):
    """Minimality of this explicit pair row, checked on ambient links."""
    row = g[end1] & g[end2] | mask(end1,end2)
    for a,b,chosen in [(end1,end2,cover[0]),(end2,end1,cover[1])]:
        outside = g[a] & ~(g[b] | (1 << b))
        bare = sum(1 << z for z in members(outside) if not g[z] & g[a])
        assert not chosen & ~outside and not bare & ~chosen
        assert independent(g,outside & ~chosen)
        for k in range((chosen ^ bare).bit_count()):
            for smaller in combinations(members(outside ^ bare),k):
                assert not independent(g,outside & ~(bare|mask(*smaller)))
        row |= chosen
    return row


def output(g,D,classes,profile):
    F,groups,_ = profile
    labels = list(members(((1 << len(g))-1) ^ D))
    assert len(labels)==15
    out=[x & D if D >> i & 1 else 0 for i,x in enumerate(g)]
    for i,s in enumerate(labels):
        for j in members(F[i]):
            edge(out,s,labels[j])
        for group,cls in zip(groups,classes):
            if group >> i & 1:
                assert not cls & ~D
                for z in members(cls):
                    edge(out,s,z)
    V=(1<<len(g))-1
    assert audit(out,V)==audit(g,D)<audit(g,V)
    return out


def tf_alpha(g):
    assert all(independent(g,x) for x in g)

    @lru_cache(None)
    def go(m):
        if not m:
            return 0
        v=max(members(m),key=lambda z:(m&g[z]).bit_count())
        rest=m^(1<<v)
        return max(go(rest),1+go(rest&~g[v]))
    return go((1<<len(g))-1)


def toy(t, protected):
    # Six roots x,u,y,v,w,l, hub 6, and the private tips of yv and wl.
    T = mask(*range(6,15))
    p = 15
    Q = mask(*range(16,20))
    H = mask(*range(20,24))
    A = mask(*range(24,24+t))
    B = A<<t
    F = mask(*range(24+2*t,33+2*t))
    g=[0]*(33+2*t+int(protected))
    def join(a,b):
        for i in members(a):
            for j in members(b):
                edge(g,i,j)
    for i in range(6):
        edge(g,i,(i+1)%6)
        edge(g,i,6)
    join(mask(2,3),mask(7,8,9,10))
    join(mask(4,5),mask(11,12,13,14))
    join(mask(0,1,2,5),Q)
    join(mask(3,4),H|mask(p))
    edge(g,p,1)
    join(mask(1,2),A)
    join(mask(0,5),B)
    join(H,Q)
    join(H,A)
    join(A,B)
    z=mask(33+2*t) if protected else 0
    if protected:
        # A common neighbour on every H-by-B pair, with bare spokes.
        f=F&-F
        join(T,F^f)
        join(T^mask(6),f)
        join(z,H|mask(p)|B|f|mask(6))
    else:
        join(T,F)
    V=(1<<len(g))-1
    assert not g[1]&g[p] and safe(g,V,63)
    i=price(g,0,1,(mask(5),mask(2,p)))
    j=price(g,2,3,(mask(1),mask(4)))
    k=price(g,4,5,(mask(3),mask(0)))
    assert [z.bit_count() for z in [i,j,k,i|j|k,j|k]]==[10,9,9,20,15]
    D=V&~(j|k)
    assert D==disjoint_union(A,B,H,Q,mask(p),F,z)
    # Every selection on T,F,z can be replaced by all of F.
    for chosen in subsets(T|F|z) if t==3 else []:
        if chosen.bit_count()>9:
            assert not safe(g,V,chosen)
    if protected:
        for b in members(B):
            for h in members(H|mask(p)):
                assert g[b]&g[h]&D == (z if h==p else z|A)
        assert all(not g[s]&g[len(g)-1] for s in members(g[-1]))
    # All non-singleton classes below consist of independent false twins.
    parts=[A,B,H,Q,mask(p)]
    for cls in parts:
        assert len({g[v] for v in members(cls)})==1
    best=0
    for chosen in subsets(31):
        old=F | sum(parts[i] for i in members(chosen))
        for roots in subsets(63):
            if safe(g,V,old|roots):
                best=max(best,(old|roots).bit_count())
    assert best==t+17
    sets = [F|H|B|mask(p),F|Q|B|mask(p),F|Q|A|mask(p)]
    assert all(safe(g,D,s) and s.bit_count()==best-3 for s in sets)
    caps = [tf_alpha(output(g,D,c,f)) for c,f in [
        ([A,B,H|mask(p),Q,0],GUARD),
        ([A,B,H,Q,mask(p)],OPPOSITE),
        ([B,A,H,Q,mask(p)],OPPOSITE),
        ([A,B,H|mask(p),Q,F&-F],GUARD)]]
    assert caps==[best+1,best+1,best+1,best]
    print("bare example",t,"order",len(g),"input",best,"outputs",*caps)


def disjoint_union(*xs):
    assert all(not x&y for x,y in combinations(xs,2))
    return sum(xs)


def split():
    # Add a private exclusive at u with two supported link edges.
    g=make()+[0]*3
    p=31
    # The crossing uy has old tip 23. Tip 20 sees u,v,w.
    for z,t in ((23,32),(20,33)):
        assert g[z]>>1&1
        edge(g,p,z)
        edge(g,p,t)
        edge(g,z,t)
    edge(g,1,p)
    V=(1<<len(g))-1
    i=price(g,0,1,(mask(5),mask(2,p)))
    j=price(g,2,3,(mask(1),mask(4)))
    k=price(g,4,5,(mask(3),mask(0)))
    assert [z.bit_count() for z in [i,j,k,i|j|k,j|k]]==[10,9,9,20,15]
    D=V&~(j|k)
    R=D&~i
    assert (D^R).bit_count()==5 and safe(g,V,63)
    H=D&g[3]&g[4]
    Q=D&g[0]&g[1]&~H
    P=mask(p)
    A=D&g[1]&~(H|Q|P)
    B=D&g[0]&~(H|Q)
    assert H&g[0]&g[1] and A&g[p] and H&g[1]&g[p]
    assert not independent(g,A|P)
    assert all(g[p]&g[z]&R for z in (23,20))
    # Root order x,u,y,v,w,l. Check both Covers assignments, including
    # that the opposite edge of a one-root triangle has to survive in D.
    for guards in ((B|Q,A|Q|H,0,0,H,0),(B|Q|H,A|Q|P,0,0,H,0)):
        for r,guard in enumerate(guards):
            for z in members(g[r]&D):
                assert g[r]&g[z] or guard>>z&1
                for z2 in members(g[z]&g[r]&D):
                    assert not (g[z]&g[z2]&D) or guard&mask(z,z2)
                for r2 in members(g[z]&g[r]&63):
                    assert (guard|guards[r2])>>z&1
    classes=[A,B,H,Q,P]
    out=output(g,D,classes,GUARD)
    seen=set()
    count=0
    for E in subsets(D):
        if not safe(out,V,E):
            continue
        hit=sum(1<<i for i,c in enumerate(classes) if c&E)
        k=GUARD[2][hit>>2][hit&3]
        assert any(r.bit_count()>=k and safe(g,V,r|E) for r in subsets(63))
        seen.add(hit)
        count+=1
    print("split example order",len(g),"masks",len(seen),"selections",count,
          "marks",audit(g,V),"to",audit(out,V))


if __name__=='__main__':
    split()
    for t in (3,4,7):
        for protected in (False,True):
            toy(t,protected)
