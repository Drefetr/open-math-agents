"""Run python -B adaptive.py with assertions enabled."""
import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
import guard
from bare import GUARD
from check import edge, members, independent, safe, subsets
from mixed import price
from witnesses import mask, audit

F, groups, _ = GUARD
lists = [(0,3,6,12), (0,6,7,14), (0,6,12,14), (1,3,6,12)]
g = [0]*46
V = (1 << len(g))-1
D = V ^ 32767
A, B, H, Q = mask(16,17), mask(18,19), mask(15), mask(20,21,22,23)
Y, L = mask(*range(7,11)), mask(*range(11,15))


def join(m, n, g=g):
    assert not m & n
    for i in members(m):
        for j in members(n):
            edge(g, i, j)


def block(b, tops, support, g=g):
    for i in range(5):
        j = (i+1)%5
        edge(g,b+i,b+j)
        edge(g,b+i,b+5+j)
        edge(g,b+j,b+5+i)
        edge(g,b+10,b+5+i)
    vertices = mask(*range(b,b+11))
    join(vertices,tops | support,g)
    return [mask(b+i,b+i+5,b+j,b+j+5) for i,j in [(0,2),(1,3)]] + [
        mask(b+4,b+9),mask(b+10)]


def covers(P, rows, g=g, V=V, D=D):
    if not safe(g,V,P):
        return False
    for i in members(P):
        rest = D & g[i] & ~rows[i]
        for x in members(rest):
            if not g[i] & g[x]:
                return False
            if any(g[x] & g[y] & D for y in members(rest & g[x])):
                return False
        for j in members(P & g[i]):
            if rest & g[j] & ~rows[j]:
                return False
    return True


def build():
    for i in range(6):
        edge(g,i,(i+1)%6)
    join(mask(6),63)
    join(Y,mask(2,3,4))
    join(L,mask(3,4,5))
    join(H,mask(1,3,4))
    join(A,mask(1,2))
    join(B,mask(0,5))
    join(Q,mask(0,1,2,5))
    a,b,c,d = block(24,Y | mask(6),Q)
    e,f,h,_ = block(35,L,A)
    return a,b,c,d,e,f,h


def run():
    guard.run(21,True)
    a,b,c,d,e,f,h = build()
    before = audit(g,V)
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D and D & i == Q | H
    assert D & g[0] & g[1] == Q and D & g[3] & g[4] == H
    assert not g[1] & g[15] and not g[0] & H
    assert covers(63,[B|Q,A|H|Q,0,0,H,0])
    assert all(independent(F,r) for r in F)
    base = [sum(m for m,t in zip((A,B,H,Q),groups) if t>>s&1) for s in range(15)]
    U = base.copy()
    for s,m in [(6,a),(3,b),(0,c|e),(1,d),(7,d),(12,f),(14,h)]:
        U[s] |= m
    out = [r & D if D>>s&1 else F[s] | U[s] for s,r in enumerate(g)]
    for s,r in enumerate(U):
        assert not r & ~D and independent(g,r)
        for z in members(r):
            out[z] |= mask(s)
        assert all(not U[t] & r for t in members(F[s]))
    after = audit(out,V)
    assert after == audit(g,D) < before
    print("order",len(g),"cap",guard.cap(g),"prices 10 9 9 marks",before,"to",after)
    exceptions = []
    for m in [0,*subsets(32767)]:
        if independent(F,m):
            aa,bb,hh,qq = (bool(m&t) for t in groups[:4])
            if m.bit_count() > 3+hh+(hh and qq and aa)+(qq and bb):
                exceptions.append(tuple(members(m)))
    assert sorted(exceptions) == lists
    # Necessary for any membership in U_s, regardless of other additions.
    possible = [sum(mask(z) for z in members(D) if not g[z] & base[s]
                    and all(not mask(z) & base[t] for t in members(F[s])))
                for s in range(15)]
    for I,top in zip(lists,[6,6,11,6]):
        K = 0
        for s in I:
            K |= U[s]
            assert not possible[s] & (B|H)
        P = mask(0,2,4,top)
        assert covers(P,[K]*15)
        print(I,"->",tuple(members(P)))
    for b,I in [(24,lists[2]),(35,lists[1])]:
        Z = mask(*range(b,b+11))
        assert sum(bool(Z & possible[s]) for s in I) == 2
        assert all(g[x] & g[y] & D for x,y in combinations(members(Z),2)
                   if g[x]>>y&1)
        # Independent third remainder after two independent rows?
        sets = [0]+[m for m in subsets(Z) if independent(g,m)]
        assert all(not independent(g,Z & ~(m|n)) for m in sets for n in sets)
    assert all(not covers(mask(*p),[D & ~(B|H)]*15)
               for p in combinations(range(6),4))
    print("no universal common quartet")


if __name__ == "__main__":
    run()
