"""Finite templates for README sections 14 onward. Python -B rigid.py."""
from itertools import combinations, product
from protected import (mask, members, edges, marks, safe, price, independent, join,
                       GUARD)

CROSS = [5,2,1,4,3,0]
T = [(6,16,17,18,19),(6,7,8,9,10),(6,11,12,13,14)]
PAIR = [(16,17),(9,10),(13,14)]
SAVE = [19,18,7,8,12,11]
BROW = mask(0,5,19,11)
HROW = mask(3,4,8,12)
ORD = range(1,10)


def core():
    g = [0]*25
    def add(v,*row):
        join(g,mask(v),mask(*row))
    def new(*row):
        g.append(0)
        add(len(g)-1,*row)
        return len(g)-1
    for r in range(6):
        add(r,(r+1)%6,*T[r//2])
    add(7,4,13)
    add(11,3,9)
    add(8,1,16)
    add(12,0,16)
    add(18,2,5,9,13)
    add(15,1,3,4,9)
    add(20,1,16,18)
    add(21,0,16,18)
    add(22,16,18,20,21,23,24)
    add(23,1,2,16)
    add(24,0,5,16)
    fixed = [15,24]
    for r in range(6):
        a = PAIR[r//2][0]
        for t in T[r//2]:
            if t != a:
                new(r,a,t)
    for r,s in [(0,5),(1,2),(3,4)]:
        new(r,s,PAIR[r//2][1],PAIR[s//2][1])
    blocks = []
    for t in [6,11,12,13,14]:
        c,d,e = new(17),new(17),new(19)
        blocks.append((c,d,e))
        add(c,d,e,t)
        add(d,e,t)
        for v in (c,d,e):
            new(1,2,16,v)
        if t == 6:
            add(c,0)
            add(d,4,13)
        else:
            for v in (c,d):
                b = new(3,4,t,v) if t == 12 else new(0,5,t,v)
                fixed.append(b)
    excluded = sorted(set(range(6,len(g))) - set(fixed)
                      - {6,11,12,13,14} - set(sum(blocks,())))
    for v in excluded:
        for a,b,options in [(0,5,[16,17,19,11,13,14]),
                            (3,4,[8,9,10,12,13,14])]:
            if not g[v] & mask(a,b):
                t = next((t for t in options if t != v and not g[v] & mask(t)), None)
                if t is not None:
                    fixed.append(new(a,b,t,v))
                    break
        else:
            raise ValueError(v)
    for v in fixed:
        if g[v] & mask(3,4):
            for pool in [(8,9,10),(12,13,14)]:
                if not g[v] & mask(*pool):
                    t = next(t for t in pool if not g[t] & g[v] & ~63)
                    add(v,t)
    return g,mask(*fixed),blocks,excluded


def check():
    g,fixed,blocks,excluded = core()
    V = (1<<len(g))-1
    D = V ^ 32767
    marked = marks(g,V)
    print("core",len(g),"fixed",fixed.bit_count(),"excluded",len(excluded))
    assert independent(g,fixed)
    assert fixed.bit_count()==64 and len(excluded)==54
    assert all(not g[v] & g[b] and g[v] & mask(b) for v,b in zip(excluded,list(members(fixed))[10:]))
    assert all(g[a] & mask(b) for a,b in combinations(range(6),2) if (b-a)%6 in (1,5))
    assert not g[1] & g[15]
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D
    B,H = g[0]&g[5]&D,g[3]&g[4]&D
    assert not fixed & ~(B|H)
    assert (g[2] & g[3] & g[4],g[3] & g[4] & g[5]) == (mask(6,7),mask(6,11))
    for r in range(6):
        link = g[r] & ~63
        pool = mask(*T[r//2])
        assert independent(g,link ^ pool)
        assert all(g[t] & g[PAIR[r//2][0]] & link for t in members(pool))
        for b in members(link & ~pool):
            if not g[b] & pool and not g[b] & mask(CROSS[r]) and not (r==1 and b==15):
                raise ValueError((r,b))
        if r < CROSS[r]:
            s = CROSS[r]
            codes = set()
            for b in members(g[r]&g[s]):
                if all(b in T[x//2] or g[b]&mask(*T[x//2]) for x in (r,s)):
                    codes.add((b in T[r//2],b in T[s//2]))
            assert len(codes)==4,(r,codes)
    for r,s,a,b in [(1,2,23,20),(0,5,24,21)]:
        path = mask(a,16,b,18)
        assert not path & ~(g[22]&g[r]&D) and path & g[s] == mask(a,18)
        assert g[a]&mask(16) and g[b]&mask(16) and g[b]&mask(18)
    assert not g[16] & g[17] & mask(3,4)
    assert not (g[0]&g[1]&g[3]&g[4]&D)
    for block in blocks:
        for v in block:
            assert g[v]&g[1]&g[2]&D and g[v]&mask(17,19)
    # One external witness per marked nonroot edge models surviving
    # witnesses inside its attached copy. Never selected.
    for a,b in marked:
        if a >= 6:
            g.append(0)
            join(g,mask(len(g)-1),mask(a,b))
    V=(1<<len(g))-1
    D=V & ~32767
    traces = 0
    for omitted in product(*blocks):
        E = fixed | (mask(*sum(blocks,())) ^ mask(*omitted))
        assert safe(g,D,E) and safe(g,V,E | mask(2,3,5))
        assert safe(g,V & ~mask(16,17,9,10,13,14,19,18,7,8,12,11),E)
        for gone,back in [((0,1,16,17),(2,3)), ((2,3,9,10),(0,4)), ((4,5,13,14),(2,3))]:
            assert safe(g,V & ~mask(*gone),E | mask(*back))
        for r in [0,2,3,4,5]:
            small = D | mask(r,CROSS[r],6)
            assert safe(g,small,E|mask(r))
        traces += 1
        assert safe(g,V,E | mask(0,2,4))
        assert E & mask(52,53) and E & mask(90)
        assert g[7]&mask(90) and not g[7]&g[90]
        assert any(E & mask(v) and E & mask(b) and g[v]&g[b]&D
                   and mask(v,b) & g[11] == mask(v,b) for v,b in [(58,64),(59,65)])
        assert safe(g,V & ~mask(*range(7,15),16,17,18,19),E|mask(0,2,4))
        assert safe(g,V & ~mask(*range(7,15),16,17,18,19),E|mask(2,3,5))

    F,(_,mb,mh,_,_),_ = GUARD
    assert independent(F,mask(0,6,12,14))
    assert all(F[i]&mb and F[i]&mh for i in (0,6,12,14))
    print("traces",traces)


def template():
    g,fixed,blocks,excluded = core()
    base = (1<<len(g))-1
    def point(row):
        g.append(0)
        join(g,mask(len(g)-1),row)
        return len(g)-1
    neutral = mask(*sum(PAIR,()))
    finite = base & ~(neutral | 63)
    assert finite.bit_count() == 132
    z, t, h = {}, {}, {}
    for j in ORD:
        h[j] = mask(*(point(mask(v)) for v in members(finite)))
        for r in range(6):
            t[j,r] = PAIR[r//2][(j-1+r)%2]
            z[j,r] = point(mask(r,t[j,r],SAVE[r]))
    b, a = point(BROW), point(HROW)
    V = (1<<len(g))-1
    marked = marks(g,V)
    assert marks(g,base) == {(u,v) for u,v in marked if v<144}
    assert not any(g[u]&g[v] for u,v in edges(g,finite|sum(h.values()))
                   if v>=144)
    assert not any(g[u]&g[v] for u,v in edges(g,mask(19,11,8,12)))
    assert all(not (g[v]&BROW and g[v]&HROW) for v in range(144,b))
    special = mask(a,b)
    for u,v in marked:
        if u>=6:
            assert not (mask(u,v)&mask(19,11,b) and mask(u,v)&mask(8,12,a))
    assert not g[a]&g[b]
    for r in (0,3,4,5):
        v = a if r in (3,4) else b
        assert g[v] & mask(SAVE[r]) and g[SAVE[r]] & mask(r)
    for gone,back in [((0,1,16,17),(2,3)), ((2,3,9,10),(0,4)), ((4,5,13,14),(2,3))]:
        assert safe(g,V & ~mask(*gone),special | mask(*back))
    assert safe(g,V,mask(a,b,2,3,5))
    assert safe(g,V,mask(a,b,0,2,4))
    cases = 0
    for j in ORD:
        zs = mask(*(z[j,r] for r in range(6)))
        for shore in [(0,2,4),(1,3,5)]:
            for bits in range(8):
                roots = mask(*(r for i,r in enumerate(shore) if bits>>i&1))
                tips = mask(*(t[j,r] for r in members(63 ^ roots)))
                M = roots | tips | zs | h[j] | special
                assert safe(g,V,M)
                for u,v in edges(g,M):
                    if u<6:
                        if tips & mask(v):
                            backups = [z[k,u] for k in ORD if t[k,u]==v]
                            assert len(backups)>=4 and not mask(*backups)&~(g[u]&g[v])
                        else:
                            assert g[v]&mask(SAVE[u])
                    else:
                        assert v in z.values() and u in members(tips)
                        assert (u,v) in marked
                cases += 1
    print("ordinary pairs",finite.bit_count(),"replacement checks",cases)
    # The abstract crossing rule. 0 means unsigned.
    for x,y,c in product([-1,0,1], repeat=3):
        if all(not any(row) or (1 in row and -1 in row)
               for row in product((x,-x),(y,-y),(c,))):
            assert x==y==c==0
    # Triple list of bonus multiplicities.
    seq = (list(ORD)*11+[10])*3
    bonus = [mask(0,*seq[i:i+3]) for i in range(0,300,3)]
    assert all(S.bit_count()==4 for S in bonus)
    assert [sum(S>>i&1 for S in bonus) for i in range(11)]==[100]+[33]*9+[3]


def equality():
    # Equality requires that every lost root/reserve has BOTH neutral
    # tips missing, and that each slot has at most one such loss.
    equal = 0
    for bits in range(1,1<<12):
        if bits.bit_count()>6:
            continue
        lost = mask(*(v for i,v in enumerate(sum(PAIR,())+tuple(SAVE))
                      if bits>>i&1))
        for roots in range(64):
            size = roots.bit_count()+bits.bit_count()
            if size>6:
                continue
            for r in range(6):
                n = ((lost|roots)&mask(r,SAVE[r])).bit_count()
                if n and (n>1 or lost&mask(*PAIR[r//2]) != mask(*PAIR[r//2])):
                    break
            else:
                good = [r for r in range(6) if not roots&mask(r,CROSS[r])]
                gain = len(set(good)&{0,2,4})
                if 2*(3-gain) >= size:
                    assert size==4 and roots in (3,12,48)
                equal += 1
    print("small nonempty equality cases",equal)


if __name__ == "__main__":
    check()
    template()
    equality()
    small = [mask(*((i+d)%13 for d in (1,-1,5,-5))) for i in range(13)]
    assert all(independent(small,row) for row in small)
    assert max(s.bit_count() for s in range(1<<13) if independent(small,s))==4
