"""Local restoration checks and intrinsic ranks for the two-shore control."""
from itertools import combinations, product
from random import Random
from exchange_circuits import subsets
from repeated_opening import links, safe


def graph(V, E):
    G = links(E, V)
    assert not any(e <= tips for tips in G.values() for e in G)
    return G


def local():
    rng = Random(151)
    count = hits = 0
    V = set(range(6))
    for _ in range(120):
        E = [e for e in combinations(range(6), 2) if e != (0, 1) and rng.random() < .54]
        G = links(E, V)
        if any(e <= tips for tips in G.values() for e in G):
            continue
        N = [{v for v in V if frozenset((i, v)) in G} for i in range(2)]
        K = N[0] & N[1]
        R = {6: N[0], 7: N[1]}
        J = [(8, 9), (10, 11)]
        tests = []
        cost = {}
        for a, b in J:
            D = set()
            O = [set(), set()]
            for v in sorted(K):
                if rng.randrange(2) and not any(e <= D | {v} for e in G):
                    D.add(v)
                else:
                    O[rng.randrange(2)].add(v)
            tests.append(D)
            for i, z in enumerate((a, b)):
                R[z] = N[i] - O[i]
                cost[z] = O[i] | {v for v in D if not G[frozenset((i, v))]}
        if any(len(L) > 2 for L in cost.values()):
            continue
        F = graph(V | set(R), E + J + [(i, v) for i in R for v in R[i]])
        assert all(bool(F[e]) == bool(G[e]) for e in G)
        for A in subsets(R):
            if not A or not safe(A, F):
                continue
            I = {z % 2 for z in A}
            choices = [[6+i] if 6+i in A else [z for z in A if z % 2 == i]
                       for i in sorted(I)]
            for T in subsets(V):
                if not safe(T | A, F):
                    continue
                for reps in product(*choices):
                    S = T | I
                    for z in reps:
                        if z % 2 not in T:
                            S = S - cost.get(z, set())
                    assert safe(S, G) and I <= S
                    assert len(S) >= len(T) - sum(6+i not in A for i in I)
                    count += 1
                    if len(I) == 2:
                        bad = sum(not D or bool(S & D) for D in tests)
                        assert bad <= len(set(range(8, 12)) - A)
                        hits += bad > 0
    assert hits
    print("restorations, mixed with missed tests:", count, hits)


def family():
    # Nonempty independent twin classes preserve supports. A maximum can
    # fill every represented class, so optimise by weights on the quotient.
    x, y, a, b, h, g, u, v, common, private, reserve, xa, ya, xb, yb = range(15)
    E = [(a,b), (x,h), (x,g), (h,a), (g,b), (h,u), (g,v), (x,private)]
    E += list(product([x,y], [a,b,common]))
    rows = {reserve: [a,b,h,g,common,private], xa: [a,h,g,private],
            xb: [b,h,g,private], ya: [a,b,common], yb: [a,b,common]}
    contacts = [(z,i) for z in rows for i in rows[z]]
    joins = [(xa,ya), (xb,yb)]
    for J in [None, [], joins[:1], joins[1:], joins]:
        V = set(range(10 if J is None else 15))
        F = graph(V, E if J is None else E + contacts + J)
        sets = [T for T in subsets(V) if safe(T, F)]
        for s,l,m in [(3,1,4), (7,9,4), (71,130,25)]:
            C = 2*s+l+m+4
            k = s+l+m-2
            w = [1,1,s,s,1,1,2,2,l,m,k-3,1,1,1,1]

            def best(req=set(), avoid=set()):
                return max(sum(w[i] for i in T) for T in sets if req <= T and not T & avoid)

            if J is None:
                assert best() == C and best({x}) == best({x,y}) == C-k
                assert best({y}) == C-(s+l-1)
                assert best({x,y}, {a,b,common}) == 6
            else:
                assert best() == C + (len(J) < 2)
    print("weighted control ranks OK")


if __name__ == "__main__":
    local()
    family()
