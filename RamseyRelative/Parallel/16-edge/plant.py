"""Local prescribed graph of Separation.md before sampling. No global cap claim."""
from itertools import combinations, product
from collections import Counter, defaultdict

assert __debug__
n, f, d = 1600, 650, 54
b = 2*n+33
r = n-f-d+11
adj = []


def new(k):
    first = len(adj)
    adj.extend({} for _ in range(k))
    return list(range(first, len(adj)))


def edge(x, y, color=-1):
    assert x != y and y not in adj[x]
    adj[x][y] = adj[y][x] = color


def row(v, s):
    return {w for w, c in adj[v].items() if w >= 6 and c in (-1, s)}


def independent(I, s):
    return all(v not in I or c == 1-s for u in I for v, c in adj[u].items())


def core(o):
    # o and o+1 are a shore; o^2 and (o^2)+1 its opposite.
    start = len(adj)
    h = {(s, i, j): new(1)[0] for s, i, j in product(range(2), range(2), range(4))}
    for (s, i, j), u in h.items():
        edge(u, o+i, s)
        if j < 2:
            edge(u, (o ^ 2)+j, i ^ j)
            if i == 0:
                edge(u, h[s, 1, j], 1-s)
        if s == 0:
            edge(u, h[1, 1-i, 1-j if j < 2 else j])
    for i, j, k in product(range(2), range(4), range(4)):
        if max(j, k) < 2:
            continue
        g, = new(1)
        edge(g, o+1-i)
        x, y = h[0, i, j], h[1, i, k]
        edge(x, y, 0)
        edge(g, x, 1)
        edge(g, y, 0)
    assert len(adj)-start == 40
    return set(range(start, len(adj)))


links = new(4)
root, p = new(2)
edge(root, p)
for i in links:
    edge(root, i, i//2)
for i, j in product(range(2), repeat=2):
    edge(i, 2+j, 1 ^ i ^ j)
cores = [core(0), core(2)]
imports = {(i, s): sorted(w for w, c in adj[i].items() if w >= 6 and c == s)
           for i in links for s in (0, 1)}
q = new(2)
edge(*q)
F, S, D, B, H = {}, {}, {}, {}, {}
for i in links:
    F[i], S[i], B[i] = new(n), new(f), new(2)
    for u in F[i]+S[i]:
        edge(i, u)
    edge(p, S[i][-1])
    edge(*B[i])
    for j in (0, 1):
        edge(B[i][j], ((i & 2) ^ 2)+j)
    for s in (0, 1):
        D[i, s] = new(d)
        for u in D[i, s]:
            edge(i, u, s)

for i in links:
    guards = iter(S[i][:-1])
    for s in (0, 1):
        pairs = H[i, s] = []
        targets = D[i, s]
        old = imports[i, 1-s]
        assert len(old) == 6
        users = defaultdict(list)
        for j, x in enumerate(D[i, 1-s]+old):
            if j < d:
                ys = [targets[j//9*9 + (j+k) % 9] for k in range(1, 5)]
            else:
                ys = targets[9*(j-d):9*(j-d)+4]
            for y in ys:
                edge(x, y, s)
                users[y].append(x)
            for k in (0, 2):
                zs = new(2)
                pairs.append(zs)
                edge(*zs, s)
                for a in (next(guards), next(guards)):
                    for z in zs:
                        edge(z, a, 1-s)
                for z, y in zip(zs, ys[k:k+2]):
                    edge(z, x, 1-s)
                    edge(z, y, 1-s)
        assert max(map(len, users.values())) <= 5
        conflicts = {pair for group in users.values() for pair in combinations(sorted(group), 2)}
        for x, y in sorted(conflicts):
            a, c = new(2)
            pairs.append([a, c])
            edge(a, c)
            edge(x, a)
            edge(y, c)
        assert len(pairs) <= r
        for _ in range(r-len(pairs)):
            a, c = new(2)
            pairs.append([a, c])
            edge(a, c)
        print('link sign guarded penalty plain', i, s, 2*(d+6), len(conflicts),
              r-2*(d+6)-len(conflicts))

# Recover the marking independently and reject monochromatic triangles and K4s.
count = Counter()
triangles = 0
for u, nb in enumerate(adj):
    for v, c in nb.items():
        if v <= u:
            continue
        common = nb.keys() & adj[v].keys()
        assert (c == -1) == (not common)
        count[c] += 1
        for w in common:
            if w > v:
                assert {c, nb[w], adj[v][w]} == {0, 1}
                assert not common.intersection(adj[w])
                triangles += 1
print('vertices bare sign0 sign1 triangles', len(adj), count[-1], count[0], count[1], triangles)
print('b f d r', b, f, d, r)
for i, s in product(links, range(2)):
    L, A = row(i, s), row(i ^ 1, s)
    assert not L & A and len(L) == n+f+d+20
    assert independent(L, s)
    pairs = H[i, s]+[B[i]]
    Q = {v for t in pairs for v in t}
    assert len(Q) == 2*len(pairs) and not Q & (L | A)
    assert len(L)+len(pairs) == b-1
    for a, c in pairs:
        assert row(a, s) & (Q | L) == {c} and row(c, s) & (Q | L) == {a}
    trace = set(F[i]+F[i ^ 1]) | (cores[i//2] & (L | A))
    for x in q:
        assert independent(trace | {x}, s) and len(trace)+1 == b
        assert (trace | {x}) - (L | A) == {x}
    print('sign x z L pairs top projections', s, i ^ 1, i, len(L), len(pairs), *q)
print('prescribed graph only; no sampled edges or global cap test')
