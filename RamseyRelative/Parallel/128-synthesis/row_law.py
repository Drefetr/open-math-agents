"""Finite tests of the selected-site law, trace prices and single opening."""
from itertools import combinations
from math import prod
from random import Random

from neutral_rows import cliques
from repeated_opening import links, safe, rank
from two_tables import subsets


def neighbours(S, G):
    return {v for e in G if e & S for v in e-S}


def test(V, edges, D):
    G = links(edges, V)
    H = links(edges, V-D)
    P = neighbours(D, G)
    if not safe(D, G) or not safe(P, G):
        return [0]*5
    T = G[frozenset(D)]
    F = T | {v for e in G if e & D and not G[e] for v in e-D}
    E = {c-D for c in cliques(G) if len(c-D) == 2 and c & D and H[c-D]}
    C = rank(G, V)
    exterior = subsets(V-D)
    d = C-max(len(X) for X in exterior if safe(X | D, G))
    Xs = [X for X in exterior if safe(X, H) and len(X) > C-2]
    actual = False
    for R in subsets(P):
        sites = {8, 9}
        out = links(edges+[(x, z) for z in sites for x in R], (V-D) | sites)
        direct = [X for X in exterior if safe(X | sites, out)]
        isolates = R-{x for e in G if e <= R for x in e}
        assert direct == [X for X in exterior if safe(X, H) and not X & isolates
                          and not any(e <= X & R for e in G)]
        actual |= max(map(len, direct))+2 <= C
    criterion = any(all(I & X or any(e <= (X & P)-neighbours(I, G) for e in G)
                        for X in Xs) for I in subsets(P) if not any(e <= I for e in G))
    assert actual == criterion
    count = 0
    pairs = 0
    for X in Xs:
        A = F & X
        K = {e for e in E if e <= X-F}
        pairs += len(K)
        assert len(A)+min(len(Y) for Y in subsets(X-F) if all(Y & e for e in K)) >= d-1
        for U in subsets(T-X):
            assert len(neighbours(U, G) & (X-P)) >= len(U)+len(X)-C
        sets = [neighbours(e, G) & (F-A) for e in K]
        load = max([1]+[sum(z in B for B in sets) for z in F-A])
        p = {v: (v+1)/10 for v in F}
        risk = prod(1-p[z] for z in A)
        risk *= prod(1-prod(1-p[z] for z in B) for B in sets)**(1/load)
        observed = sum(prod(p[z] if z in I else 1-p[z] for z in F)
                       for I in subsets(F-A) if all(I & B for B in sets))
        assert observed <= risk+1e-10
        count += 1
    return [1, count, pairs, int(actual), int(not actual)]


def shortcut(m, t):
    V, edges = set(), []

    def vertex(*adj):
        v = max(V, default=-1)+1
        V.add(v)
        edges.extend((v, w) for w in adj)
        return v

    gates, tips, private, others = [], [], [], []
    for _ in range(m):
        u = vertex()
        v = vertex(u)
        gates.append((u, v))
        T = [vertex(u, v) for _ in range(t)]
        tips.append(T)
        others.append(vertex(v, *T))
        for s in T:
            a = vertex(s, u)
            b = vertex(a, u)
            c = vertex(b, u)
            private.extend([a, b, c, vertex(c, s, u)])
    others.extend(vertex(*private) for _ in range(m*(t-2)-1))
    for (u, _), (w, _) in combinations(gates, 2):
        for _ in range(m+2):
            p = vertex(u)
            others.extend([p, vertex(p, w)])
    leaves = {x: vertex(x) for x in private+others}
    old = len(V)
    V.difference_update(gates[0])
    sites = [vertex(*tips[0]) for _ in range(t)]
    out = links(edges, V)
    assert len(V) == old+t-2
    assert all(not out[frozenset(pair)] for pair in leaves.items())
    assert all(not out[frozenset((s, z))] for s in tips[0] for z in sites)
    assert all(set(T) <= out[frozenset(pair)] for pair, T in zip(gates[1:], tips[1:]))
    top = set(leaves.values()).union(*tips, [u for u, v in gates[1:]])
    assert safe(top, out) and len(top) == len(leaves)+m*(t+1)-1


def obstruction(k):
    u, v, z, f, r, leaf = range(6)
    path = list(range(6, 6+2*k))
    cycle = [z]+path
    edges = [(u, v), (v, z), (r, leaf)] + [(u, a) for a in cycle]
    edges += [(r, a) for a in path]+list(zip(cycle, cycle[1:]+[z]))
    pairs = [{z, f}]+[set(path[i:i+2]) for i in range(0, len(path), 2)]
    n = max(path)+1
    slots = []
    for a, b in combinations(cycle+[f], 2):
        if {a, b} not in pairs:
            slots.append((a, n, n+1, b))
            edges.extend([(a, n), (n, n+1), (n+1, b)])
            n += 2
    V = set(range(n))
    G = links(edges, V)
    H = links(edges, V-{u, v})
    for a, b, c, d in slots:
        assert all(not G[frozenset(e)] for e in [(a, b), (b, c), (c, d)])
    def fill(S):
        return S | {leaf} | {c if a in S else b for a, b, c, d in slots}
    assert safe(fill({u, v, f}), G) and safe(fill({u, z, f}), G)
    witnesses = [fill(pair) for pair in pairs]
    assert all(safe(X, H) for X in witnesses)
    for S in subsets(cycle+[f]):
        gain = len(S)-sum(a in S and d in S for a, b, c, d in slots)
        assert gain <= 2 and (gain == 2) == (S in pairs)
    def missed(R):
        out = links(edges+[(x, n) for x in R], V-{u, v} | {n})
        return {i for i, X in enumerate(witnesses) if safe(X | {n}, out)}
    failures = [missed(R) for R in subsets(cycle)]
    assert all(failures) and all({i} in failures for i in range(k+1))
    assert not missed(set(path) | {f})


if __name__ == "__main__":
    rng = Random(151)
    total = [0]*5
    V = set(range(8))
    for _ in range(350):
        edges = [(0, 1), (0, 2), (1, 2)]
        for x in range(3, 8):
            kind = rng.randrange(5)
            if kind in (0, 1):
                edges.append((0, x))
            elif kind == 2:
                edges.append((1, x))
        side = {x: u for u, x in edges if x > 2}
        for x, y in combinations(range(2, 8), 2):
            if x in side and y in side and side[x] != side[y]:
                continue
            if rng.random() < .3:
                edges.append((x, y))
        G = links(edges, V)
        if not any(e <= L for e in G for L in G.values()):
            total = [a+b for a, b in zip(total, test(V, edges, {0, 1}))]
    print("graphs, selections, private edges, success, failure", total)
    assert min(total[:4]) > 0
    for k in (2, 3, 4):
        obstruction(k)
    print('minimal obstructions and enlarged rows passed')
    for m in (2, 3, 5):
        shortcut(m, m+3)
    print("one-pair shortcuts passed")
