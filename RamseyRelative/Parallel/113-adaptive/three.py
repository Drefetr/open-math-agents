"""Sharp threshold of three optional labels. Run python -B three.py."""
from itertools import combinations
from math import prod
from adaptive import (F, groups, lists, mask, members, independent, edge, safe,
                      price, audit, block, covers, subsets, join, Y, L)

g = [0]*16
hub,p = mask(6),mask(15)


def new(n):
    start = len(g)
    g.extend([0]*n)
    return mask(*range(start,start+n))


A,B1,B2,H0,Q,z = map(new,(2,7,7,6,4,1))
B,H = B1|B2,H0|p
for i in range(6):
    edge(g,i,(i+1)%6)
for m,t in [(hub,63),(Y,mask(2,3,4)),(L,mask(3,4,5)),(p,mask(1,3,4)),
            (A,mask(1,2)),(B,mask(0,5)),(H0,mask(3,4)),(Q,mask(0,1,2,5)),
            (A|Y|L|z,B),(H0,Q)]:
    join(m,t,g)

sevens = []


def seven(tops,left,right):
    b = len(g)
    M = new(7)
    for i in range(7):
        for k in [1,2]:
            edge(g,b+i,b+(i+k)%7)
    c,d = mask(b),mask(b+1,b+5)
    join(tops,c|d,g)
    join(left,c,g)
    join(right,d,g)
    sevens.append(M)
    return c,d


ca,da = seven(hub,mask(2),mask(4))
cl = dl = 0
for _ in range(5):
    ci,di = seven(L|z,B1,B2)
    cl |= ci
    dl |= di

n = len(g)
Z,Zp = new(11),new(11)
a,b,c,d = block(n,Y|hub,Q,g)
e,f,h,j = block(n+11,L,A,g)
fives = []
for i in members(Z|Zp):
    M = mask(i) | new(4)
    cycle = list(members(M))
    for x,y in zip(cycle,cycle[1:]+cycle[:1]):
        edge(g,x,y)
        assert not g[x] & g[y]
    fives.append(M)

V = (1<<len(g))-1
D = V ^ 32767
base = [sum(m for m,t in zip((A,B,H,Q),groups) if t>>s&1) for s in range(15)]
small = base.copy()
for s,m in [(6,ca),(0,da),(3,da)]:
    small[s] |= m
U = small.copy()
for s,m in [(6,a),(3,b),(0,c|e|cl),(1,d),(7,d),(12,f|dl),(14,h)]:
    U[s] |= m


def output(rows):
    out = [r & D if D>>s&1 else F[s] | rows[s] for s,r in enumerate(g)]
    for s,m in enumerate(rows):
        assert not (m & ~D or base[s] & ~m)
        assert independent(g,m) and independent(F,F[s])
        assert all(not rows[t] & m for t in members(F[s]))
        for v in members(m):
            out[v] |= mask(s)
    assert audit(out,V) == audit(g,D)
    return out


def family():
    pieces = sevens+fives
    union = B|H
    choices = []
    for M in pieces:
        assert not M & union
        union |= M
        k = 4 if M in sevens else 2
        sets = [m for m in subsets(M) if safe(g,V,m)]
        assert max(m.bit_count() for m in sets) == k
        best = [m for m in sets if m.bit_count() == k]
        assert len(best) == (14 if k == 4 else 5)
        for m in subsets(M):
            if m.bit_count() <= 2 or independent(g,m):
                assert any(not m & t for t in best)
        if k == 4:
            assert all(t & (ca|da|cl|dl) for t in best)
        choices.append(best)
    assert union == D & ~(A|Q|z)
    # Each ambient bare pair in the union must be internal. No edge
    # can lose its last mark on D. All triangles are internal too.
    for x,y in combinations(members(union),2):
        if not g[x] & mask(y):
            continue
        tips = g[x] & g[y]
        if tips:
            assert tips & D
        else:
            assert any(M & mask(x) and M & mask(y) for M in pieces)
        for v in members(tips & union):
            assert any(mask(x,y,v) & ~M == 0 for M in pieces)
    E = B | H | sum(next(t for t in best if not t & (dl|Z|Zp)) for best in choices)
    assert E.bit_count() == 89 and safe(g,D,E) and safe(g,V,E|mask(2,3,5))
    print("traces",prod(map(len,choices)),"size",E.bit_count())
    return E


def exclusion():
    for I in lists:
        for s in I:
            assert F[s] & groups[1] and F[s] & groups[2]
    assert all(g[v] & Z == Z for v in members(Y|hub|Q))
    assert all(g[v] & Zp == Zp for v in members(L|A))
    for M,I,t in [(Z,lists[2],groups[3]),(Zp,lists[1],groups[0])]:
        assert sum(bool(mask(s)&t) for s in I) == 2
        rows = [0]+[m for m in subsets(M) if independent(g,m)]
        assert all(not independent(g,M & ~(r|s)) for r in rows for s in rows)


def run():
    before = audit(g,V)
    i = price(g,0,1,(mask(5),mask(2,15)))
    j = price(g,2,3,(mask(1),mask(4)))
    k = price(g,4,5,(mask(3),mask(0)))
    assert [m.bit_count() for m in (i,j,k,i|j|k)] == [10,9,9,20]
    assert V ^ (j|k) == D and D & i == Q | p
    R = D & ~i
    assert D & g[0] & g[1] == Q and D & g[3] & g[4] == H
    assert g[1] & R == A == g[1] & g[2] & R
    assert g[0] & R == B == g[0] & g[5] & R
    assert covers(63,[B|Q,A|H|Q,0,0,H,0],g,V,D)
    for left,right in [(A|Y,B),(Q,H0),(p,mask(1))]:
        for x in members(left):
            for y in members(right):
                assert g[x] & mask(y) and not g[x] & g[y]
    E = family()
    exclusion()
    initial,limited,final = map(output,(base,small,U))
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
        print(I,"->",tuple(members(P)))
    assert all(safe(out,V,E|mask(12,13,14)) for out in (limited,final))
    after = audit(final,V)
    assert after < before
    print("order",len(g),"prices 10 9 9 caps 92 93 92 marks",before,after)


if __name__ == "__main__":
    run()
