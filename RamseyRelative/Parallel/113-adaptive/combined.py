"""Simultaneous tight separation. Run python -B combined.py."""
from itertools import combinations
from adaptive import (guard, F, groups, lists, mask, members, independent, edge,
                      safe, price, audit, block, covers, subsets, Y, L)

g,A,B,H0,Q,blocks,su,sx = guard.build(21,True)
n = len(g)
old = g.copy()
p = mask(15)
H = H0 | p
hub = mask(6)
support = A & -A
assert independent(g,Q | Y | hub) and independent(g,support | L)
g.extend([0]*66)
a,b,c,d = block(n,Y|hub,Q,g)
e,f,h,j = block(n+11,L,support,g)
Z,Zp = a|b|c|d,e|f|h|j
for i in range(22):
    triple = (n+i,n+22+2*i,n+23+2*i)
    for x,y in combinations(triple,2):
        edge(g,x,y)
    blocks.append(tuple(mask(x) for x in triple))

V = (1 << len(g))-1
D = V ^ 32767
base = [sum(m for m,t in zip((A,B,H,Q),groups) if t>>s&1) for s in range(15)]
ca,da,_ = blocks[0]
cl,dl,_ = blocks[2]
U = base.copy()
for s,m in [(6,a|ca),(3,b|da),(0,c|e|da|cl),(1,d),(7,d),(12,f|dl),(14,h)]:
    U[s] |= m


def output(rows):
    out = [r & D if D>>s&1 else F[s] | rows[s] for s,r in enumerate(g)]
    for s,m in enumerate(rows):
        assert not (m & ~D or base[s] & ~m)
        assert independent(g,m) and independent(F,F[s])
        assert all(not rows[t] & m for t in members(F[s]))
        for z in members(m):
            out[z] |= mask(s)
    assert audit(out,V) == audit(g,D)
    return out


def traces():
    # The union of all traces has no intrinsic bare pair. Its only
    # triangles use all three parts of one block, so none survives.
    union = B | H
    size = union.bit_count()
    for parts in blocks:
        assert len({m.bit_count() for m in parts}) == 1
        for m in parts:
            assert m and not union & m and independent(g,m)
            union |= m
        for m,t in combinations(parts,2):
            assert all(g[v] & t == t for v in members(m))
        size += 2*parts[0].bit_count()
    assert size == 92 and not union & (A|su|Q)
    for x,y in combinations(members(union),2):
        if not g[x] & mask(y):
            continue
        assert g[x] & g[y] & D
        for z in members(g[x] & g[y] & union):
            assert any(all(mask(x,y,z) & m for m in parts) for parts in blocks)
    # One representative omits d_L and all new centres.
    E = union ^ (ca | blocks[1][0] | dl | Z | Zp)
    assert E.bit_count() == size and safe(g,D,E)
    assert safe(g,V,E|mask(2,3,5))
    return E


def exclusion():
    for I in lists:
        for s in I:
            for t in (groups[1],groups[2]):
                assert F[s] & t
    assert all(g[v] & Z == Z for v in members(Y|hub|Q))
    assert all(g[v] & Zp == Zp for v in members(L|support))
    for M,I,t in [(Z,lists[2],groups[3]),(Zp,lists[1],groups[0])]:
        assert sum(bool(mask(s)&t) for s in I) == 2
        rows = [0]+[m for m in subsets(M) if independent(g,m)]
        assert all(not independent(g,M & ~(r|s)) for r in rows for s in rows)
    assert B and B & g[0] & g[5] == B and H & g[3] & g[4] == H
    assert not g[1] & g[15]


def run():
    assert n == 101 and guard.cap(old) == 51
    oldV = (1<<n)-1
    for i,r in enumerate(old):
        assert g[i] & oldV == r
        assert all(not (g[i] & g[j] & ~oldV) for j in members(r))
    before = audit(g,V)
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D and D & i == Q | p
    R = D & ~i
    assert D & g[0] & g[1] == Q and D & g[3] & g[4] == H
    assert g[1] & R == A | su and g[0] & R == B | sx
    assert g[1] & g[2] & R == A and g[0] & g[5] & R == B
    assert covers(63,[B|Q,A|H|Q,0,0,H,0],g,V,D)
    E = traces()
    exclusion()
    initial,final = output(base),output(U)
    assert independent(g,A|su) and independent(g,B|sx)
    # Two adjacent labels suffice for the cap-only test by old projection.
    small = base.copy()
    small[6] |= ca
    small[0] |= da
    small[3] |= da
    assert covers(mask(0,2,4,6),[A|Q|ca|da]*15,old,oldV,D & oldV)
    assert safe(output(small),V,E|mask(12,13,14))
    exceptional = []
    for m in [0,*subsets(32767)]:
        if independent(F,m):
            aa,bb,hh,qq = (bool(m&t) for t in groups[:4])
            if m.bit_count() > 3+hh+(hh and qq and aa)+(qq and bb):
                exceptional.append(tuple(members(m)))
    assert sorted(exceptional) == lists
    for I,top in zip(lists,[6,6,11,6]):
        K = 0
        for s in I:
            K |= U[s]
        P = mask(0,2,4,top)
        assert covers(P,[K]*15,g,V,D)
        assert safe(initial,V,E|mask(*I))
        assert not safe(final,V,E|mask(*I))
        print(I,"->",tuple(members(P)))
    assert safe(final,V,E|mask(12,13,14))
    after = audit(final,V)
    assert after < before
    print("order",len(g),"prices 10 9 9 exterior",E.bit_count())
    print("blocks",len(blocks),"traces",3**len(blocks))
    print("caps 95 96 95 marks",before,after,after)


if __name__ == "__main__":
    run()
