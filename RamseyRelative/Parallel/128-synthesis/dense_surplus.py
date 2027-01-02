"""Finite support bounds, actual installation and balanced trace bill."""
from itertools import combinations, product
from math import comb
from fractions import Fraction
from repeated_opening import links, safe, rank
from two_tables import subsets


def h(p, k):
    return comb(p, k) if p < 2*k else comb(p-1, k-1)


def profile(n, k):
    types = list(map(set, combinations(range(n), k)))
    best = [0]*(n+1)

    def search(live, used, count):
        best[len(used)] = max(best[len(used)], count)
        while live:
            i = live.pop()
            search([j for j in live if types[i] & types[j]], used | types[i], count+1)

    search(list(range(len(types))), set(), 0)
    assert best[k:] == [h(p, k) for p in range(k, n+1)]
    print("support profile", n, k, best[k:])


def finite():
    tests = 0
    for k in range(2, 40):
        for n in range(2*k+1, 3*k):
            Q = comb(n, k)
            for m in [1, 3, n]:
                for b in [1, max(1, m*Q//n), m*Q]:
                    def slack(p):
                        return b*p-m*h(p, k)
                    assert min(map(slack, range(k, n+1))) == min(map(slack, [k, 2*k-1, 2*k, n]))
                    tests += 1
    print("endpoint tests", tests)
    for k in range(14, 101):
        n = 3*k-1
        for p in range(k, n):
            assert Fraction(h(p, k), h(n, k)) <= Fraction(p, n)-Fraction(1, 20)
    for n in [30, 60, 100, 180]:
        t = 4**n+1
        for i in range((n+2)//3, n//2-3):
            s = (t*i+n-1)//n
            if 2*n*s > (n-8)*t:
                continue
            k = (n*s+t-1)//t+1
            Q = comb(n, k)
            b = t//n
            m = (n*b-s)//h(n, k)
            assert m*Q > t and m*Q*(s+1) <= t*(t-s)
            assert all(b*p-m*h(p, k) >= s for p in range(k, n+1))


def actual():
    # Five original matching edges. Independently assign each mate to
    # one packet or leave it outside. Singleton classes, one site per pair.
    A, W = set(range(5)), set(range(5, 10))
    edges = [(i, i+5) for i in A]
    G = links(edges, A | W)
    C = rank(G, A | W)
    H = links(edges, W)
    exterior = [T for T in subsets(W) if safe(T, H)]
    types = [set(T) for T in combinations(A, 2)]
    base = [(10+i, 10+j) for i, j in combinations(range(10), 2) if not types[i] & types[j]]
    sites = set(range(10, 20))
    Q = links(base, sites)
    families = [J for J in subsets(sites) if safe(J, Q)]
    assert all(not L for L in Q.values())
    count = [0, 0, 0]
    # Canonical assignments by packet sizes, giving every partition up to symmetry.
    for sizes in product(range(6), repeat=5):
        if sum(sizes) > 5 or list(sizes) != sorted(sizes):
            continue
        assign = [i for i, a in enumerate(sizes) for _ in range(a)]
        owner = dict(zip(sorted(W), assign))
        out = base + [(10+i, v) for i, row in enumerate(types) for v in owner if owner[v] in row]
        graph = links(out, W | sites)
        assert all(not L for L in graph.values())
        traces = {}
        excess = False
        for T in exterior:
            D = frozenset(owner[v] for v in T if v in owner)
            d = C-len(T)
            traces[D] = min(d, traces.get(D, C))
            for J in families:
                if not safe(T | J, graph):
                    continue
                B = set().union(*(types[i-10] for i in J))
                assert not B & D and len(J) <= h(len(B), 2)
                if len(J) > d:
                    excess = True
                    loss = sum(i+5 in T for i in B)
                    assert loss >= len(B)-d and len(B)-d >= len(B)-h(len(B), 2)+1
        if not excess:
            count[0] += 1
        elif traces[frozenset()] < h(5, 2):
            count[1] += 1
        else:
            count[2] += 1
            bill = Fraction(0)
            for D, d in traces.items():
                p = next((p for p in range(2, 5) if h(p, 2) > d), None)
                if p is not None:
                    bill += Fraction(comb(5, p)*comb(5-p, len(D)), comb(5, len(D)))
            assert bill >= 1
    assert all(count)
    print("cap preserved, full avoidance, proper support", count)


if __name__ == "__main__":
    profile(5, 2)
    profile(6, 3)
    profile(7, 3)
    finite()
    actual()
