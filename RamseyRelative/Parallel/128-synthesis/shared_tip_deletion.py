"""Intrinsic restoration and exact bipartite threshold checks."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from tip_schedules import graph, subsets, safe
from repeated_opening import links


def check(V, E, Z, X, Y, Q, h, slots, pair_limit=None):
    old = graph(V, E)
    A = X | Y
    W = V-Z
    assert not A & Z
    H = graph(W, E)
    N = {i: {v for v in W if frozenset((i,v)) in H} for i in A}
    rows, loss, site = {}, {}, {}
    for i in A:
        for j in range(1,h[i]+1):
            z = len(V)+len(rows)
            site[z] = (i,j)
            loss[z] = set(slots[:j] if i in X else slots[-j:])
            rows[z] = N[i]-loss[z]
    joins = []
    for z,u in combinations(rows,2):
        i,p = site[z]
        j,q = site[u]
        if (i,j) not in Q and (j,i) not in Q:
            continue
        high = (p+q >= pair_limit if pair_limit is not None else
                p*h[j]+q*h[i] > h[i]*h[j])
        if high or j in N[i]:
            joins.append((z,u))
        if high:
            assert not rows[z] & rows[u]
    F = graph(W | set(rows), E+joins+[(z,v) for z in rows for v in rows[z]])
    total = mixed = 0
    parts = [T for T in subsets(W) if safe(T,H)]
    for B in subsets(rows):
        if not B or not safe(B,F):
            continue
        I = {site[z][0] for z in B}
        p = {i:max([site[z][1] for z in B if site[z][0]==i],default=0) for i in A}
        if pair_limit is not None:
            assert len(I)==1 or sum(p.values()) < pair_limit
        else:
            f = {i:Fraction(p[i],h[i]) for i in A}
            cuts = sorted({0,1} | {f[i] for i in X} | {1-f[i] for i in Y})
            avg = 0
            for a,b in zip(cuts,cuts[1:]):
                t = Fraction(a+b,2)
                J = {i for i in X if t<f[i]} | {i for i in Y if t>1-f[i]}
                assert J <= I and all(not {i,j} <= J for i,j in Q)
                avg += (b-a)*sum(h[i] for i in J)
            assert avg == sum(p.values())
        for T in parts:
            if not safe(T | B,F):
                continue
            S = T | I
            for i in I-T:
                z = min(z for z in B if site[z][0]==i)
                S -= loss[z]
            assert I <= S and safe(S,H) and safe(S,old)
            assert len(S) >= len(T)+len(B)-sum(p.values())
            total += 1
            mixed += len(I)>1
    return total,mixed


def sample():
    rng = Random(151)
    for kind in ("adjacent","nonadjacent","bipartite"):
        count = mixed = 0
        for _ in range(40):
            V = set(range(7))
            if kind=="bipartite":
                X,Y = {0,1},{2,3}
                Q = list(product(X,Y))
                h = {0:1,1:2,2:3,3:2}
                slots,limit = [4,5],None
            else:
                X,Y = {0},{1}
                Q = [(0,1)]
                h = {0:2,1:2}
                slots,limit = [2,3,4,5],4
            E = [(i,j) for i,j in combinations(V,2)
                 if j>=len(X|Y) and rng.random()<.55]
            if kind=="adjacent":
                E.append((0,1))
            G = links(E,V)
            if any(e <= t for t in G.values() for e in G):
                continue
            n,m = check(V,E,{6},X,Y,Q,h,slots,limit)
            count += n
            mixed += m
        assert mixed
        print(kind,count,mixed)


def control(h):
    V = set(range(h+4))
    slots = list(range(2,h+3))
    E = list(product([0,1],slots))+[(0,h+3)]
    X,Y = list(range(h+4,2*h+4)),list(range(2*h+4,3*h+4))
    F = graph(V | set(X+Y), E+
              [(x,v) for i,x in enumerate(X,1) for v in slots[i:]+[h+3]]+
              [(y,v) for j,y in enumerate(Y,1) for v in slots[:-j]]+
              [(x,y) for i,x in enumerate(X,1) for j,y in enumerate(Y,1) if i+j>=h+1])
    # Enumerate site and pivot choices. The old contacts are independent.
    assert not any(F.values())
    L = set(X+Y) | {0,1}
    R = V-L
    assert all(e & L for e in F)
    assert max(len(T)+sum(all(frozenset((i,v)) not in F for i in T) for v in R)
               for T in subsets(L) if safe(T,F)) == h+2


if __name__ == "__main__":
    sample()
    for h in (2,4,7):
        control(h)
    print("component ranks OK")
