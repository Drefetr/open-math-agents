"""Compare adaptive matching with direct exchanges and actual rebuilt ranks."""
from functools import lru_cache
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe
from exchange_circuits import subsets


def matching(L, w, F):
    owner = {}

    def augment(i, seen):
        for u, v in F:
            if u != i or v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = i
                return True
        return False

    for i in L:
        for _ in range(w[i]):
            augment(i, set())
    return len(owner)


def check(G, C, T, B, P, h, e):
    I, L, R = T & B, B-T, T-B
    w = {i:1+h[i] for i in B}
    direct = max(len(J)-len(X)+sum(h[i] for i in I | J)-e*(P <= I | J)
                 for J in subsets(L) for X in subsets(R) if safe((T-X) | J,G))
    assert direct <= C-len(T)
    F = {pair for pair in G if not G[pair]}
    F.update(pair | {x} for pair in G for x in G[pair])
    choices = [list(product(f & L, f & R)) for f in F if f <= B | T]
    assert all(choices)
    best = -1000
    for edges in product(*choices):
        costs = [matching(L,w,edges)+e]
        costs.extend(w[i]+matching(L-{i},w,edges) for i in P-I)
        best = max(best,sum(h[i] for i in I)+sum(w[i] for i in L)-min(costs))
    assert best == direct
    return any(len(c)>1 for c in choices)


def trials():
    rng = Random(151)
    V = set(range(7))
    total = tri = nontrivial = 0
    for _ in range(160):
        E = [p for p in combinations(V,2) if rng.random() < .45]
        G = links(E,V)
        if any(p <= t for t in G.values() for p in G):
            continue
        sets = [S for S in subsets(V) if safe(S,G)]
        C = max(map(len,sets))
        d = {frozenset(S): C-max(len(T) for T in sets if S <= T) for S in sets}
        for _ in range(7):
            B = rng.choice(sets)
            h = {i:rng.randint(1,3) for i in B}
            bad = [J for J in subsets(B) if d[frozenset(J)] < sum(h[i] for i in J)]
            if bad:
                P = rng.choice([J for J in bad if not any(X < J for X in bad)])
                e = sum(h[i] for i in P)-d[frozenset(P)]
                nontrivial += len(P)>1
            else:
                P,e = set(),0
            for i in B-P:
                h[i] = 0
            for T in sets:
                tri += check(G,C,T,B,P,h,e)
                total += 1
    assert nontrivial and tri
    print("returns, ambiguous projections, nonsingleton batches:",total,tri,nontrivial)


def independence(V,E):
    N = {v:set() for v in V}
    for x,y in E:
        N[x].add(y)
        N[y].add(x)
    assert all(not N[x] & N[y] for x,y in E)

    @lru_cache(None)
    def opt(S):
        if not S:
            return 0
        v = min(S,key=lambda i:len(N[i] & S))
        take = 1+opt(S-N[v]-{v})
        return take if len(S & N[v]) <= 1 else max(take,opt(S-{v}))
    return opt(frozenset(V))


def family(b,D,E,m):
    A = set(range(b))
    ind = [I for I in subsets(A) if all(not {x,y} <= I for x,y in D)]
    s = max(len(I | J) for I in ind for J in ind)
    a = independence(A,E)
    C = b+(m+1)*b
    hubs = {(i,-1) for i in A}
    parents = {(i,j) for i in A for j in range(m+2)}
    leaves = {(i,j+m+2) for i,j in parents if j != m+1}
    edges = [((i,j),(i,j+m+2)) for i,j in parents if j != m+1]
    edges += [((x,j),(y,j)) for x,y in D for j in (0,1)]
    edges += [((x,j),(y,k)) for x,y in E for j,k in product(range(2,m+2),repeat=2)]
    assert independence(hubs | parents | leaves,
                        edges+[((i,-1),(i,j)) for i,j in parents]) == C
    copies = {(i,-2-j) for i in A for j in (0,1)}
    def fibre(v):
        i,j = v
        return [v,(i,-2-j)] if j in (0,1) else [v]
    F = [pair for x,y in edges for pair in product(fibre(x),fibre(y))]
    U = parents | leaves | copies
    assert independence(U,F) == C-b+a+2*max(map(len,ind))
    assert independence(U,F+[((i,-2),(i,-3)) for i in A]) == C-b+a+s


def component_data(n,edges):
    A = set(range(n))
    assert independence(A,edges) > 0
    sets = [I for I in subsets(A) if all(not {x,y} <= I for x,y in edges)]
    return max(map(len,sets)),max(len(I | J) for I in sets for J in sets)


def price():
    F = [(i,j) for i,j in combinations(range(16),2) if (i^j).bit_count() in (1,4)]
    f,g = component_data(16,F)
    p,q = component_data(6,[(i,(i+1)%5) for i in range(5)])
    b = 14*16
    a,s,w = 14*f,11*g+8*q,2*(11*f+8*p)
    assert (a,s,w) == (70,150,158)
    assert b-a-s == a+w-b == 4
    print("component prices and both cap differences OK")


if __name__ == "__main__":
    price()
    trials()
    pentagon = [(i,(i+1)%5) for i in range(5)]
    family(6,pentagon,[(0,1),(2,3),(4,5)],2)
    family(5,[],pentagon,3)
    print("physical ranks OK")
