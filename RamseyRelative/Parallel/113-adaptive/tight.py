"""Tight extension of the 113 example. Run python -B tight.py."""
from itertools import combinations

import adaptive as old
from adaptive import (F, groups, lists, mask, members, independent, edge, safe,
                      price, audit, subsets)

a,b,c,d,e,f,h = old.build()
g = old.g


def add(n):
    start = len(g)
    g.extend([0]*n)
    return mask(*range(start,start+n))


def expand(v,n):
    extra = add(n-1)
    old.join(extra,g[v])
    return extra


A,Q = old.A,old.Q
B = old.B | expand(18,2)
p = mask(15)
H0 = add(5)
H = H0 | p
old.join(H0,mask(3,4) | Q)
old.join(A,B)
# Blow up the copy of cycle vertex 0 and the apex in each block.
a0,d0,e0,t0 = (expand(v,n) for v,n in [(29,5),(34,5),(40,4),(45,4)])
Z = mask(*range(24,35)) | a0 | d0
Zp = mask(*range(35,46)) | e0 | t0
X = mask(29,34,40,45) | a0 | d0 | e0 | t0
pairs = []
for v in members((Z | Zp) ^ X):
    leaf = add(1)
    old.join(mask(v),leaf)
    pairs.append(mask(v) | leaf)

V = (1 << len(g))-1
D = V ^ 32767
E = B | H | X | (sum(pairs) & ~(Z | Zp))
C = E.bit_count()+3
base = [sum(m for m,t in zip((A,B,H,Q),groups) if t>>s&1) for s in range(15)]
U = base.copy()
for s,m in [(6,a|a0),(3,b),(0,c|e|e0),(1,d|d0),(7,d|d0),(12,f),(14,h)]:
    U[s] |= m


def covers(P,W):
    assert safe(g,V,P)
    for r in members(P):
        rest = D & g[r] & ~W[r]
        for x in members(rest):
            assert g[x] & g[r]
            assert all(not g[x] & g[y] & D for y in members(g[x] & rest))
        for s in members(P & g[r]):
            assert not rest & g[s] & ~W[s]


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


def cap_proof():
    # Disjoint parts. Each of the last two parts costs a whole shore
    # if any top in that part is selected.
    parts = [A|B|mask(0,5),Q|H0|mask(3,4),p|mask(1),mask(2)] + pairs
    bounds = [4,6,1,1] + [1]*len(pairs)
    for part,bound in zip(parts,bounds):
        assert max(m.bit_count() for m in subsets(part) if safe(g,V,m)) == bound
    for tops,left,right in [(old.Y|mask(6),a0|mask(29),d0|mask(34)),
                            (old.L,e0|mask(40),t0|mask(45))]:
        assert tops.bit_count() == left.bit_count() == right.bit_count()
        for i,j in combinations([tops,left,right],2):
            assert all(g[v] & j == j for v in members(i))
        parts.append(tops|left|right)
        bounds.append((left|right).bit_count())
    used = 0
    for part in parts:
        assert not used & part
        used |= part
    assert used == V and sum(bounds) == C
    assert safe(g,V,E|mask(2,3,5)) and safe(g,D,E)


def exclusion():
    # Upper envelopes for each row, ignoring restrictions between additions.
    possible = [sum(mask(z) for z in members(D) if not g[z] & base[s]
                    and all(not mask(z) & base[t] for t in members(F[s])))
                for s in range(15)]
    for I in lists:
        assert all(not possible[s] & (B|H) for s in I)
    assert all(g[v] & Z == Z for v in members(old.Y | mask(6) | Q))
    assert all(g[v] & Zp == Zp for v in members(old.L | A))
    for start,block,I in [(24,Z,lists[2]),(35,Zp,lists[1])]:
        assert sum(bool(possible[s] & block) for s in I) == 2
        core = mask(*range(start,start+11))
        rows = [0]+[m for m in subsets(core) if independent(g,m)]
        assert all(not independent(g,core & ~(i|j)) for i in rows for j in rows)
    assert not g[1] & g[15]
    assert B == D & g[0] & g[5] & ~Q and H == D & g[3] & g[4]


def run():
    before = audit(g,V)
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D and D & i == Q | p
    assert D & g[0] & g[1] == Q and D & g[1] & g[2] & ~Q == A
    covers(63,[B|Q,A|H|Q,0,0,H,0])
    cap_proof()
    exclusion()
    initial,final = output(base),output(U)
    exceptions = []
    for m in [0,*subsets(32767)]:
        if independent(F,m):
            aa,bb,hh,qq = (bool(m&t) for t in groups[:4])
            if m.bit_count() > 3+hh+(hh and qq and aa)+(qq and bb):
                exceptions.append(tuple(members(m)))
    assert sorted(exceptions) == lists
    for I,top in zip(lists,[6,6,11,6]):
        K = 0
        for s in I:
            K |= U[s]
        P = mask(0,2,4,top)
        covers(P,[K]*15)
        assert safe(initial,V,E|mask(*I))
        assert not safe(final,V,E|mask(*I))
        print(I,"->",tuple(members(P)))
    assert safe(final,V,E|mask(12,13,14))
    after = audit(final,V)
    assert after < before
    print("order",len(g),"prices 10 9 9 exterior",E.bit_count())
    print("caps",C,C+1,C,"marks",before,after,after)


if __name__ == "__main__":
    run()
