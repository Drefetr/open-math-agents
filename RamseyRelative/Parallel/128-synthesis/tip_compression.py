"""Check the two distinct omission budgets and the control independently."""
from functools import lru_cache
from itertools import product
from random import Random
from tip_schedules import graph, subsets, safe


def allocate(n, a, dx, dy, nu):
    b = n-1-a
    z = min(nu, dx+dy-n)
    zx = min(z, (dx-b)//2)
    zy = z-zx
    hx = max(1, b+zx, n-dy+zy)
    hy = n-hx
    for h, f, d in [(hx, zx, dx), (hy, zy, dy)]:
        assert 0 <= 2*f <= d-b
        assert max(1, b+f) <= h <= d-f
    return hx, hy, zx, zy


def install(V, E, slots, hx, hy):
    G = graph(V, E)
    N = [{v for v in V if frozenset((i,v)) in G} for i in (0,1)]
    assert set().union(*slots) == N[0] & N[1]
    assert sum(map(len, slots)) == len(N[0] & N[1])
    rows, losses = {}, {}
    X = list(range(max(V)+1, max(V)+1+hx))
    Y = list(range(X[-1]+1, X[-1]+1+hy))
    for i, sites in enumerate([X, Y]):
        for j, v in enumerate(sites, 1):
            losses[v] = set().union(*(slots[-j:] if i else slots[:j]))
            rows[v] = N[i]-losses[v]
    joins = [(x,y) for i,x in enumerate(X,1) for j,y in enumerate(Y,1)
             if i+j >= len(slots)]
    F = graph(V | set(rows), E + joins + [(z,u) for z in rows for u in rows[z]])
    assert all(bool(F[e]) == bool(G[e]) for e in G)
    assert all(not F[frozenset(e)] for e in joins)
    return G, F, X, Y, losses


def local(rng):
    # A doubled slot at either end, middle singleton, random private contacts.
    total = mixed = 0
    for _ in range(16):
        V = set(range(8))
        E = list(product([0,1], range(2,7))) + [(2,3),(5,6)]
        for u in [0,2,4,5]:
            if rng.randrange(2):
                E.append((u,7))
        G,F,X,Y,L = install(V,E,[{2,3},{4},{5,6}],2,2)
        for A in subsets(X+Y):
            if not A or not safe(A,F):
                continue
            reps = {i: min(A & set(W)) for i,W in enumerate([X,Y]) if A & set(W)}
            for T in subsets(V):
                if not safe(T | A,F):
                    continue
                U = T.copy()
                for i,z in reps.items():
                    if i not in T:
                        U -= L[z]
                        U.add(i)
                assert safe(U,G)
                if len(reps) == 2:
                    mixed += 1
                    assert len(U) >= len(T)+len(A)-2
                else:
                    assert len(U) >= len(T)+len(A)-3
                total += 1
    assert mixed
    print("safe projections and mixed cases:", total, mixed)


def best(G, w, force):
    # Branch on actual forbidden cliques. The helper leaves alone are grouped.
    conflicts = {e for e in G if not G[e]}
    conflicts.update(e | {u} for e in G for u in G[e])
    @lru_cache(None)
    def opt(S):
        for e in conflicts:
            if e <= S:
                return max((opt(S-{u}) for u in e-force), default=-10000)
        return sum(w[i] for i in S)
    return opt(frozenset(range(len(w))))


def control(s):
    A = range(7,7+s)
    B = range(7+s,7+2*s)
    Z = range(7+2*s,9+3*s)
    V = set(range(9+3*s))
    E = [(0,2),(0,3),(2,4),(3,5),(0,6)] + list(product(A,B))
    E += list(product([0,1], list(A)+list(B)+list(Z)))
    E += [(2,u) for u in A] + [(3,u) for u in B]
    slots = [{u,v} for u,v in zip(A,B)] + [{u} for u in Z]
    G,F,X,Y,_ = install(V,E,slots,s,s+2)
    w = [1]*len(V)
    w[4] = w[5] = 2
    C = 3*s+7
    assert best(G,w,set()) == C
    for I in [{0},{1},{0,1}]:
        assert best(G,w,I) == C-(2*s+1)
    assert best(F,w+[1]*(len(X)+len(Y)),set()) == C
    print("control shore, cap, gain:", s,C,len(X)+len(Y))


if __name__ == "__main__":
    rng = Random(151)
    for _ in range(10000):
        n = rng.randrange(2,100000)
        a = rng.randrange((n+1)//2,n)
        dx = rng.randrange(n-a,a+1)
        dy = rng.randrange(n-dx,a+1)
        allocate(n,a,dx,dy,rng.randrange(n))
    local(rng)
    control(2)
    control(3)
