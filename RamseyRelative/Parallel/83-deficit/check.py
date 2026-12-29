"""Complete small graph checks and a second evaluation of the row tables."""
from collections import Counter
from itertools import combinations
from math import comb

# Equal-sized layers, then oriented differences from lower to higher layer.
G51 = (17, [(7, 8), (2, 6), (1, 4)], [(0, 1, 4, 5), (0, 3, 6), (4, 9, 14)])
G58 = (29, [(4, 6, 7, 9), (4, 6, 13, 14)], [(0, 2, 3, 5)])


def check_graph(data, cap):
    n, steps, cross = data
    layers = range(len(steps))
    V = range(n * len(steps))
    directed = dict(zip(combinations(layers, 2), cross, strict=True))

    def edge(u, v):
        if u > v:
            return edge(v, u)
        i, j = u // n, v // n
        d = (v - u) % n
        if i == j:
            return min(d, n - d) in steps[i]
        return d in directed[i, j]

    assert all(not edge(x, x) for x in V)
    assert not any(edge(x, y) and edge(y, z) and edge(x, z)
                   for x, y, z in combinations(V, 3))
    adj = [sum(1 << y for y in V if edge(x, y)) for x in V]
    count = Counter()

    def grow(available, k):
        count[k] += 1
        while available:
            bit = available & -available
            available -= bit
            grow(available & ~adj[bit.bit_length() - 1], k + 1)

    grow((1 << len(V)) - 1, 0)
    assert max(count) == cap
    print(len(V), "polynomial", [count[k] for k in range(cap + 1)])

    # Build a second representation by developing the base edges.
    nbr = [set() for _ in V]

    def add(i, j, d):
        for a in range(n):
            x, y = n*i + a, n*j + (a+d) % n
            nbr[x].add(y)
            nbr[y].add(x)

    for i, row in enumerate(steps):
        for d in row:
            add(i, i, d)
    for (i, j), row in directed.items():
        for d in row:
            add(i, j, d)
    for x in V:
        assert nbr[x] == {y for y in V if edge(x, y)}
        assert all(nbr[x].isdisjoint(nbr[y]) for y in nbr[x])

    # Enumerate independent subsets per layer by include/exclude.
    def subsets(P):
        if not P:
            yield frozenset()
            return
        x = max(P)
        rest = P - {x}
        yield from subsets(rest)
        for S in subsets(rest - nbr[x]):
            yield S | {x}

    rows = [sorted(subsets(set(range(n*i, n*i+n))), key=len, reverse=True)
            for i in layers]
    hist = Counter()
    if len(steps) == 3:
        A, B, C = rows
        banned = {S: set().union(*(nbr[x] for x in S)) for S in A + B}
        for X in A:
            for Y in B:
                if Y.isdisjoint(banned[X]):
                    bad = banned[X] | banned[Y]
                    z = next(len(Z) for Z in C if Z.isdisjoint(bad))
                    hist[len(X) + len(Y) + z] += 1
    else:
        A, B = rows
        for X in A:
            if X and 0 not in X:  # Simultaneous translation fixes zero in X.
                continue
            bad = set().union(*(nbr[x] for x in X))
            y = next(len(Y) for Y in B if Y.isdisjoint(bad))
            hist[len(X) + y] += 1
    assert max(hist) == cap
    print(len(V), "layers", [len(row) for row in rows], sorted(hist.items()))


def ext(s, b):
    if b == s:
        L = b + (b*s + b)//2
    else:
        L = b + b*s + comb(s-b+3, 3) - 1
        if (s, b) == (4, 3):
            L -= 3
    if (s, b) == (5, 0):
        L = 51
    if (s, b) == (5, 4):
        L = 21
    pure = (0, 2, 5, 8, 13, 19)[s]
    return L + min(L, pure - int(L > pure))


def charge(r, b):
    # A nondecreasing upper bound on twice the independent-set shortfall.
    return 4*b + (r-b >= 9) + (r-b >= 12)


def tables():
    E = [[ext(s, b) for b in range(s+1)] for s in range(5)]
    assert E == [[0], [4, 4], [13, 10, 10], [26, 20, 18, 16],
                 [46, 36, 31, 27, 26]]
    for r in range(9, 13):
        line = []
        for h in range(8, r+1):
            s = r-h
            line.append(max(8 + 2*(r+s+1)*h + 4*E[s][b] + h*charge(r, b)
                            for b in range(s+1)))
        slope = min((line[0] - val)//i for i, val in enumerate(line) if i)
        assert slope == (27 if r == 11 else 35)
        # q <= N and strictly positive saving imply N < line[0]/8.
        upper = max(N for N in range(1, line[0]//8 + 1)
                    if 8*N*N + slope*16 <= line[0]*N)
        assert upper == (26, 38, 49, 62)[r-9]
        print("ordinary", r, line, "slope", slope, "order", upper)
    for D in (11, 12):
        line = []
        for h in range(8, D+1):
            s = 12-h
            line.append(max(8 + 2*(15+s)*(h-1) + 4*(h-4) + 4*E[s][b] +
                            h*(charge(D, b) + 2*(D-11)) + 27*(h-8) - 408 - 6*h
                            for b in range(D-h+1)))
        assert max(line) <= (42 if D == 11 else 90)
        print("shifted", D, line)
    assert 42*7 + 90 < 27*16
    E.append([ext(5, b) for b in range(6)])
    assert E[5] == [69, 58, 49, 45, 39, 38]
    for D in (12, 13):
        line = []
        for h in range(8, D+1):
            s = 13-h
            line.append(max(8 + 2*(16+s)*(h-1) + 4*(h-4) + 4*E[s][b] +
                            h*(charge(D, b) + 2*(D-12)) + 35*(h-8) - 512 - 6*h
                            for b in range(D-h+1)))
        assert max(line) == (50 if D == 12 else 92)
        print("next shifted", D, line)
    assert 50*8 + 42*2 < 35*16
    for k in (2, 4, 8, 16):
        D = {9: 14, 10: 7, 11: 2, 12: 0}
        gain = sum(min(a*i.bit_count()+d for a, d in D.items()) for i in range(k))
        print("components", k, k+1+gain)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so all assertions are checked")
    tables()
    check_graph(G51, 11)
    check_graph(G58, 12)
