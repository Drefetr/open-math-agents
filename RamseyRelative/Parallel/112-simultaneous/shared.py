"""Shared-witness obstruction. Run with python -B, standard library only."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "JointRepair"))
from guard import audit, cap, edge, independent, mask, members, price, safe, GUARD

if not __debug__:
    raise RuntimeError("Assertions required")


def build(n, m):
    assert m >= 6 and n >= 4*m+16
    g = [0]*18

    def new(k=1):
        i = len(g)
        g.extend([0]*k)
        return ((1 << k)-1) << i

    def join(S, T):
        assert not S & T
        for i in members(S):
            for j in members(T):
                edge(g, i, j)

    x, u, y, v, w, l, a = [mask(i) for i in range(7)]
    Y, L = mask(7,8,9,10), mask(11,12,13,14)
    p, z, r = mask(15), mask(16), mask(17)
    zz, su = new(), new()
    A0, A1, A2 = new(n-2*m-4), new(m), new(m)
    C, D, F = new(), new(), new()
    B0, B1, B2 = new(n-2*m), new(m), new(m)
    A, B = A0 | A1 | A2 | C | D | F, B0 | B1 | B2
    H = new(4)
    q0, q1, q2, q3 = [new() for _ in range(4)]
    Q = q0 | q1 | q2 | q3
    for i in range(6):
        edge(g, i, (i+1)%6)
    join(a, 63)
    join(Y, y | v | w)
    join(L, v | w | l)
    join(p, u | v | w)
    join(H, v | w | (A ^ A1) | Q)
    join(Q, x | u)
    join(Q ^ q0, y | l)
    join(q0, A1 | B1)
    join(A, u | y)
    join(B, x | l)
    join(A0, B)
    join(B0, (A ^ A0) | su)
    join(Y | L, A1 | A2 | B1 | B2)
    join(z | zz, p | Q | A1 | A2 | B1 | B2 | C | D | F)
    join(r, p | Q | B0)
    join(su, u | q0 | q1 | z)
    blocks = []
    for k in (1,m,m):
        c, d, e = new(k), new(k), new(k)
        join(c, d | e)
        join(d, e)
        blocks.append((c,d,e))
    (sx,d,e), (cy,dy,ey), (cl,dl,el) = blocks
    join(sx, x | a | q0 | q1 | z | A2)
    join(d, w | a | q2 | zz | C)
    join(e, q3 | zz | D)
    join(cy | dy, Y | z | zz)
    join(cl | dl, L | z | zz)
    join(cy, A1 | q1)
    join(dy, A2 | q2)
    join(cl, B1 | q1 | C)
    join(dl, B2 | q2 | D)
    join(ey | el, F | q3)
    def bare_join(left, right):
        for h in members(left):
            assert g[h] & right == right
            assert all(not g[h]&g[b] for b in members(right))

    bare_join(A0, B)
    bare_join(B0, (A ^ A0) | su)
    bare_join(H, (A ^ A1) | Q)
    bare_join(Y, B1 | B2)
    bare_join(L, A1 | A2)
    bare_join(p, z | zz | r)
    bare_join(r, Q | B0)
    return g, A, B, H, Q, blocks, su, sx


def run(n,m):
    g, A, B, H, Q, blocks, su, sx = build(n,m)
    V = (1 << len(g))-1
    p = mask(15)
    print("order",len(g), "marks",audit(g,V),flush=True)
    i = price(g, 0, 1, (mask(5), mask(2, 15)))
    j = price(g, 2, 3, (mask(1), mask(4)))
    k = price(g, 4, 5, (mask(3), mask(0)))
    assert [s.bit_count() for s in [i,j,k,i|j|k,j|k]] == [10,9,9,20,15]
    D = V & ~(j|k)
    R = D & ~i
    assert A | su == g[1] & R and A == g[1] & g[2] & R
    assert B | sx == g[0] & R and B == g[0] & g[5] & R
    assert g[4] & g[3] & D == H | p and not (H | p) & Q
    assert not g[1] & g[15] and safe(g,V,63)
    assert all(g[15] & g[h] == 0 for h in members(g[15] & D))
    assert all(g[b] & g[h] & D for b in members(B | sx) for h in members(H | p))
    q0 = Q & -Q
    q1 = q0 << 1
    for centre, tip in [(su,A),(sx,B)]:
        start = tip & g[next(members(q0))]
        assert start.bit_count() == m
        assert not (start | q0 | centre | q1) & ~g[16]
        assert all(g[next(members(centre))] & q for q in (q0,q1))
    T = sum(map(sum,blocks))
    assert all(g[i]&A and g[i]&Q for i in members(T))
    for block in blocks:
        for c,d in combinations(block,2):
            assert all(g[x]&d == d for x in members(c))
    C = n+4*m+10
    assert len(g) == 2*n+6*m+30
    W = R & ~(A|B|H)
    assert W & g[16] & g[next(members(q0))] == sx | su
    net, (ga,gb,gh,gq,_), _ = GUARD
    sites = mask(0,6,12,14)
    assert independent(net,sites) and ga&mask(6) and gq&sites == mask(12,14)
    assert all(net[i]&gb and net[i]&gh for i in members(sites))
    (_,d,e), _, (cl,dl,el) = blocks
    assert g[6] & D == sx|d and g[4]&d and g[0]&sx
    assert g[3]&g[4]&g[5] == mask(6,11,12,13,14)
    assert g[3]&g[4]&g[2] == mask(6,7,8,9,10)
    traces = 0
    for omitted in product(*blocks):
        E = (T ^ sum(omitted)) | p | H | B
        assert safe(g,D,E) and E.bit_count()==C-3
        assert safe(g,V,E | mask(2,3,5))
        traces += 1
        assert E & (sx|d)
        for t in range(11,15):
            pairs = cl if E & cl else dl
            arm = B & g[t] & g[next(members(pairs))]
            assert arm.bit_count()==m and not (pairs|arm)&~(E&g[t])
            assert all(g[i]&arm==arm and g[16]&mask(i) for i in members(pairs))
            assert g[16]&arm == arm
        for s in range(7,11):
            assert sum(not (g[s]&g[b]) for b in members(B&g[s])) == 2*m
    other = T ^ (sx | blocks[1][2] | blocks[2][2])
    for base in (B,A | su):
        E = other | p | Q | base
        assert safe(g,D,E) and E.bit_count()==C-3
        assert safe(g,V,E | mask(2,3,5))
        traces += 1


    assert traces == 29 and cap(g)==C
    print("cap",C,"traces",traces,"joint lower bound",m+1)
    # Erase spokes only within D. At each centre the deleted
    # neighbours and retained neighbours must both be independent.
    h = [row & D if mask(i)&D else 0 for i,row in enumerate(g)]
    before = audit(h,D)
    for i in members(cl|dl):
        lose = mask(16,18) | (el if mask(i)&cl else 0)
        assert lose & h[i] == lose and independent(h,lose)
        assert independent(h,h[i]^lose)
        for j in members(lose):
            assert h[i]&h[j]
            h[j] ^= mask(i)
        h[i] ^= lose
    after = audit(h,D)
    assert after < before
    for t in range(11,15):
        contacts = g[t] & (D & ~(A|Q))
        assert all(g[t]&g[i] for i in members(contacts))
        assert not g[t]&mask(0,2) and not contacts&g[3]
        for i,j in combinations(members(contacts),2):
            if g[i]&mask(j):
                assert h[i]&mask(j) and not h[i]&h[j]
    print("D marks",before,"to",after,"residual hub singleton",next(members(d)))

if __name__ == "__main__":
    run(40,6)
    run(44,7)
