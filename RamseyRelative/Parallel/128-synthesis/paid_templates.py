"""Local checks of PaidTemplates, with supports rebuilt after every payment."""
from itertools import combinations, product
from fractions import Fraction as F
from math import prod

from repeated_opening import links, rank, safe


def sets(V):
    for i in range(len(V)+1):
        for T in combinations(V, i):
            yield set(T)


def gadget():
    V = set("xzuvybdw")
    edges = ["xu","xv","zu","zv","uv","vy","yb","bd","dx","zw"]
    G = links(edges, V)
    assert rank(G, V) == 4
    table = {}
    for drop_d, paid in product(range(2), repeat=2):
        B = V-{"x"}-({"d"} if drop_d else set())
        H = links(edges, B)
        U = B-({"z"} if paid else set())
        J = links(edges, U)
        best = {}
        for T in sets(U):
            if not safe(T, J):
                continue
            hit = "d" in T
            assert safe(T, H)
            if paid and not hit:
                assert safe(T | {"x"}, G)
            best[hit] = max(best.get(hit, 0), len(T))
        assert best[False] == 4-paid
        table[drop_d, paid] = best

    # Five-cycle with two nonadjacent anchors 0 and 2.
    Q = {1, 3, 4}
    rows = {1:{0,1}, 3:{1}, 4:{0}}
    for p in (2,3,5):
        j = p-2
        for paid in product(range(2), repeat=p):
            cap = 0
            for hit in product(range(2), repeat=2):
                hits = {i for i in range(2) if hit[i]}
                allowed = {v for v in Q if not rows[v] & hits}
                slots = max(len(I) for I in sets(allowed) if not {3,4} <= I)
                assert j+slots <= p-len(hits)
                exterior = sum(table[i>=2, paid[i]][i in hits] for i in range(p))
                cap = max(cap, exterior+slots)
            assert cap == 4*p-j+p-sum(paid)


def packages():
    P = [{1,2},{2,3},{3,4},{2,5}]
    p = [F(1,4),F(2,3),F(1,5),F(1,2)]
    I, K = {0,1,2}, {3}
    bill = fail = F(0)
    for S in sets(range(4)):
        prob = prod(q if i in S else 1-q for i,q in enumerate(p))
        bill += prob*len(set().union(*(P[i] for i in S)))
        if not S & K and len(S & I) < 2:
            fail += prob
    assert bill == sum(1-prod(1-p[i] for i in range(4) if w in P[i])
                       for w in range(1,6))
    coef = [F(1)]
    for i in I:
        coef = [a*(1-p[i])+b*p[i] for a,b in zip(coef+[0],[0]+coef)]
    assert fail == (1-p[3])*sum(coef[:2])


def selectors():
    # C5 has rank two even after one deletion. Four indices suffice.
    pairs = list(combinations(range(4), 2))
    B = set(range(5))
    edges = [(i,(i+1)%5) for i in B]
    N = [{1,4},{0,2}]
    for deletion in [set()]+[{i} for i in B]:
        V = B-deletion
        G = links(edges,V)
        assert rank(G,V) == 2
        if not deletion:
            assert all(rank(G,V-S) == 2 for S in N)
            assert rank(G,V-N[0]-N[1]) == 1
    for removed in [set()]+[{i} for i in range(4)]+[set(e) for e in pairs]:
        assert set(range(4))-removed
    for D in sets(range(4)):
        lost = sum(set(e) <= D for e in pairs)
        assert len(D)-lost <= 1


if __name__ == "__main__":
    gadget()
    packages()
    selectors()
    print("Diamond payments, anchor demands, overlapping packages and selectors passed.")
