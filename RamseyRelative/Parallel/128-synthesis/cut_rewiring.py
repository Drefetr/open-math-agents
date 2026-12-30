"""Finite checks for CutRewiring.md. Run with assertions enabled."""
from fractions import Fraction
from itertools import combinations, product


def powers(s):
    return [frozenset(t) for k in range(len(s)+1) for t in combinations(s, k)]


def conflicts(v, e):
    tri = {frozenset(t) for t in combinations(v, 3)
           if all(frozenset(p) in e for p in combinations(t, 2))}
    return tri | {p for p in e if not any(p <= t for t in tri)}


def safe(v, e):
    bad = conflicts(v, e)
    return [x for x in powers(v) if not any(t <= x for t in bad)]


def maxima(v, e):
    choices = safe(v, e)
    return [x for x in choices if not any(x < y for y in choices)]


def rank(v, e):
    return max(map(len, safe(v, e)))


def matching(edges):
    return max((t for t in powers(edges) if len(set().union(*t)) == 2*len(t)), key=len)


def edge(a, b):
    return frozenset((a, b))


def check(a, b, e):
    grid = list(product(a, b))
    degrees = {v: sum(v in p for p in e) for v in a | b}
    def clashes(p, q):
        x, y = p
        u, v = q
        return (x == u and edge(y, v) in e) or (y == v and edge(x, u) in e)
    legal = [f for f in powers(grid) if not any(clashes(p, q) for p, q in combinations(f, 2))]
    rect = list(product(maxima(a, e), maxima(b, e)))
    cert = {}
    values = {}
    switches = {}
    for f in legal:
        values[f] = rank(a | b, e | {frozenset(p) for p in f})
        cert[f] = {(x, y): matching(f & set(product(x, y))) for x, y in rect}
        assert values[f] == max(len(x)+len(y)-len(cert[f][x, y]) for x, y in rect)
        switches[f] = [frozenset(p for p in f if not clashes(p, z)) | {z} for z in grid]
    count = 0
    for cap in range(max(rank(a, e), rank(b, e)), values[frozenset()]):
        r = {(x, y): len(x)+len(y)-cap for x, y in rect if len(x)+len(y) > cap}
        bounds = {}
        weights = {}
        for (x, y), k in r.items():
            def cost(j):
                return sum(sum(sorted((degrees[v] for v in s), reverse=True)[:j])
                           for s in (x, y))
            bounds[x, y] = cost(k)
            weights[x, y] = Fraction(1, (len(x)-k+1)*(len(y)-k+1)+cost(k)-cost(k-1))
        phi = {f: sum(weights[t]*max(0, k-len(cert[f][t])) for t, k in r.items())
               for f in legal}
        for f in legal:
            assert (phi[f] == 0) == (values[f] <= cap)
            if phi[f] and all(phi[g] >= phi[f] for g in switches[f]):
                assert sum(weights[t]*bounds[t] for t in r) >= 1
            for z, g in zip(grid, switches[f]):
                gain = loss = 0
                for t, k in r.items():
                    m = list(cert[f][t])[:k]
                    if len(m) < k and z[0] in t[0] and z[1] in t[1] and all(
                            i != z[0] and j != z[1] for i, j in m):
                        gain += weights[t]
                    loss += weights[t]*sum(clashes(p, z) for p in m)
                assert phi[g]-phi[f] <= loss-gain
                count += 1
    return len(legal), count


def cycle(k):
    rim = set(range(2*k))
    p = 2*k
    e = {edge(x, (x+1) % (2*k)) for x in rim}
    original = e | {edge(p, x) for x in (0, 1, 3, 6)}
    assert rank(rim | {p}, original) == k
    assert rank(rim | {p}, e | {edge(p, 0), edge(p, 3)}) == k
    assert all(rank(rim | {p}, e | {edge(p, i)}) > k for i in rim)
    assert Fraction(4, k+2) < 1


def reservoir(s, t):
    groups = [set(range(i*s, (i+1)*s)) for i in range(2)]
    groups += [set(range(2*s+i*t, 2*s+(i+1)*t)) for i in range(2)]
    g = {edge(u, v) for i in (0, 2) for u, v in product(groups[i], groups[i+1])}
    cross = {edge(sorted(groups[i])[j], sorted(groups[j+2])[i]) for i, j in product(range(2), repeat=2)}
    v = set().union(*groups)
    assert len(set().union(*cross)) == 8
    assert conflicts(v, g | cross) == g | cross
    assert rank(v, g | cross) == s+t-1


if __name__ == "__main__":
    total = moves = 0
    for n in (1, 2):
        a, b = set(range(n)), set(range(n, 5))
        for e in powers([edge(x, y) for side in (a, b) for x, y in combinations(side, 2)]):
            if n == 1 and len(e) == 6:
                continue
            m, k = check(a, b, e)
            total += m
            moves += k
    print(total, "legal cut graphs,", moves, "weighted cell switches")
    for k in (4, 5, 6):
        cycle(k)
    for s, t in ((2, 2), (2, 3), (3, 3)):
        reservoir(s, t)
    print("cycle and four-contact controls passed")
