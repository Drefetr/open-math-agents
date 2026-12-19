"""Exact replay for Stars.md. All local colourings are finite masks."""
import json
import sys
from pathlib import Path
from collections import defaultdict
from itertools import permutations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "transition"))
from Corners31 import P, corner, freeze, incompatible

@lru_cache(None)
def blocked(k):
    return P.blocked(L[k])

def markings(k, opposite):
    g = L[k]
    if any((len(N) > 4 for N in g)):
        return
    n = len(g)
    t = sum(map(len, g)) // 2
    candidates = []
    for w in range(1 << n):
        m = set(P.bits(w))
        if n == 8 and any((i not in m and (len(N) > 3 or len(N - m) > 1) for i, N in enumerate(g))):
            continue
        C = sum((P.PRICE[len(N)][len(N & m)] for i, N in enumerate(g) if (i in m) == (n == 8)))
        s = 488 + 1680 * (n - 8) - 104 * t + (C if n == 8 else -C)
        if 0 <= s <= 512:
            candidates.append((m, s))
    for x, Y in enumerate(g):
        for y in Y:
            if x < y and any((not m & {x, y} for m, s in candidates)) and P.impossible(g, x, y):
                candidates = [(m, s) for m, s in candidates if m & {x, y}]
    if not candidates:
        return
    edges, base = blocked(k)
    groups = {(x, y): P.pair_blocks(g, edges, base, x, y) for x, y in edges}
    for m, s in candidates:
        D = set(base)
        while D:
            old = len(D)
            for x, y in edges:
                if not m & {x, y}:
                    P.sieve(D, *groups[x, y])
            if old == len(D):
                break
        if D and (not any((i not in m and len(N) == 4 and (not P.obstruction(4, set(P.families(g, i, 4)), opposite)) for i, N in enumerate(g)))):
            yield (m, s, frozenset(D))

def signature(rec):
    i, m, s = rec
    g = L[i]
    a = len(g) - 8
    lab = [(int(u in m), len(g[u]), len(m & g[u])) for u in range(len(g))]
    return (a, tuple(((lab[u], tuple(sorted((lab[v] for v in g[u])))) for u in range(len(g)))))

def sieve(I):
    Opp = defaultdict(lambda: defaultdict(lambda: 100000))
    V = defaultdict(lambda: 100000)
    for i in I:
        a, li = sig[i]
        for (b, p, q), neigh in li:
            Opp[a, b, p, q][neigh] = min(Opp[a, b, p, q][neigh], records[i][2])
            for c, v, w in neigh:
                V[b, c, a, p, q, v, w] = min(V[b, c, a, p, q, v, w], records[i][2])

    @lru_cache(None)
    def lower(a, b, p, q, neigh, budget):
        best = 10000
        for other, cost in Opp[b, a, p, q].items():
            if cost >= best or cost > budget:
                continue
            for perm in set(permutations(other)):
                if all((c == d and V[a, b, c, v, w, x, y] <= budget - cost for (c, v, w), (d, x, y) in zip(neigh, perm))):
                    best = cost
                    break
        return best

    def keep(i):
        a, li = sig[i]
        budget = 512 - records[i][2]
        return sum((lower(a, b, p, q, neigh, 512) for (b, p, q), neigh in li)) <= budget
    return set(filter(keep, I))

@lru_cache(None)
def blocks(k, x):
    g = L[k]
    n = len(g)
    E, D = blocked(k)
    Z = sorted(g[x])
    p = len(Z)
    pos = Z + sorted(set(range(n)) - {x} - g[x])
    whole = (1 << (1 << n - 1)) - 1
    ones = [sum((1 << j for j in range(1 << n - 1) if j >> i & 1)) for i in range(n - 1)]
    choices = [(0, 0) if x in (a, b) else (ones[pos.index(a)] | ones[pos.index(b)], whole ^ ones[pos.index(a)] & ones[pos.index(b)]) for a, b in E]
    vs = [E.index(tuple(sorted([x, z]))) for z in Z]
    mask = sum((1 << j for j in vs))
    forms = []
    F = {}
    for d in D:
        r = d & ~mask
        if r not in F:
            base = whole
            for i, pair in enumerate(choices):
                if not mask >> i & 1:
                    base &= pair[d >> i & 1]
            for j in range(n - 2, p - 1, -1):
                base = (base | base >> (1 << j)) & (1 << (1 << j)) - 1
            F[r] = base
        v = sum((1 << j for j, i in enumerate(vs) if d >> i & 1))
        forms.append((r, F[r], v, d))
    return forms

@lru_cache(None)
def allpairs(k, m):
    g = L[k]
    E, D = blocked(k)
    groups = {(x, y): P.pair_blocks(g, E, D, x, y) for x, y in E if x not in m and y not in m}
    return (D, tuple(groups.values()))

def keep(k, m, D):
    _, groups = allpairs(k, frozenset(m))
    R = set(D)
    while R:
        old = len(R)
        for g in groups:
            P.sieve(R, *g)
        if old == len(R):
            break
    return frozenset(R)

@lru_cache(None)
def variants(p, order):
    return tuple((1 << sum((1 << j for j, t in enumerate(order) if w >> t & 1)) for w in range(1 << p)))

@lru_cache(None)
def permute(Z, F, G):
    p = len(Z)
    ret = set()
    for perm in permutations(range(p)):
        W = tuple((Z[i] for i in perm))
        tr = variants(p, perm)
        ret.add((W, sum((tr[i] for i in P.bits(F))), sum((tr[i] for i in P.bits(G)))))
    return ret

@lru_cache(None)
def features(k, x, D):
    groups = defaultdict(list)
    for r, F, v, d in blocks(k, x):
        if d in D:
            groups[r, F].append((v, d))
    out = []
    for (_, F), W in groups.items():
        if not F:
            continue
        G = sum((1 << v for v, d in W))
        out.append((F, G, tuple(W)))
    return out

def step(H):
    allop = defaultdict(set)
    rows = defaultdict(list)
    for i, D in H.items():
        k, m, s = records[i]
        g = L[k]
        a = len(g) - 8
        for x, N in enumerate(g):
            b = int(x in m)
            Z = tuple((int(z in m) for z in sorted(N)))
            u = features(k, x, D)
            for F, G, W in u:
                for T, FF, GG in permute(Z, F, G):
                    allop[b, a, T].add((FF, GG))
            rows[i].append(((a, b, Z), u))

    @lru_cache(None)
    def indices(tag):
        d = 1 << len(tag[-1])
        has = [0] * d
        contains = [0] * d
        for j, (f, g) in enumerate(allop[tag]):
            bit = 1 << j
            for z in P.bits(f):
                has[z] |= bit
            for z in P.bits(g):
                contains[z] |= bit
        return (has, contains)

    @lru_cache(None)
    def support(tag, F, G):
        has, contains = indices(tag)
        mask = (1 << len(allop[tag])) - 1
        for z in P.bits(F):
            mask &= contains[z]
        for z in P.bits((1 << len(has)) - 1 ^ G):
            mask &= ~has[z]
        return sum((1 << z for z in P.bits(G) if mask & has[z]))
    R = {}
    for i, D in H.items():
        k, m, s = records[i]
        left = set(D)
        for tag, u in rows[i]:
            for F, G, W in u:
                S = support(tag, F, G)
                for v, d in W:
                    if not S >> v & 1:
                        left.discard(d)
            if not left:
                break
        if left:
            left = keep(k, m, left)
        if left:
            R[i] = left
    return R


def price_check(I):
    constants = json.loads((HERE / 'Price.json').read_text())
    price = {freeze(z[:-1]): z[-1] for z in constants[-1]}
    roles = defaultdict(set)
    for i in I:
        k, m, s = records[i]
        g = L[k]
        total = constants[len(g)-8]
        for x, Y in enumerate(g):
            for y in Y:
                if y <= x:
                    continue
                key = corner(k, m, x, y)
                cost = price.get(key, 0)
                total += cost
                a, (b, p), (c, q), F, H = key
                roles[a, b, c, p, q].add((cost, F))
                roles[a, c, b, q, p].add((cost, H))
        assert total <= 1000*s, (k, m, s, total)
    tests = 0
    for (a, b, c, p, q), U in roles.items():
        if not a >= b >= c:
            continue
        for z in ((d, j) for d in range(2, 5) for j in range(d+1)):
            V = roles.get((b, a, c, p, z), ())
            W = roles.get((c, b, a, z, q), ())
            for (u, F), (v, H), (w, J) in product(U, V, W):
                if u+v+w < 0:
                    tests += 1
                    assert incompatible(F, H, J)
    bound = constants[0]*15 + constants[1]*16
    assert bound == 773321 > 512000
    print(tests, 'negative corner triples fail, scaled slack at least', bound)


def main():
    global L, records, sig
    P.L = P.links()
    L = P.L[:68]
    assert list(map(len, L)) == [8]*7+[9]*61
    opp5 = P.allroot(L[7:], 5)
    assert not P.obstruction(5, opp5, opp5)
    opposite = P.allroot(L[:7], 4)
    records = []
    H = {}
    for k in range(len(L)):
        for m, s, D in markings(k, opposite):
            H[len(records)] = D
            records.append((k, m, s))
    sig = [signature(r) for r in records]
    I = set(H)
    print('Markings', len(I), flush=True)
    for _ in range(2):
        I = sieve(I)
        print('Local slack test', len(I), flush=True)
    H = {i: H[i] for i in I}
    print('Starting words', sum(map(len, H.values())), flush=True)
    for _ in range(3):
        H = step(H)
        print('Matching stars', len(H), sum(map(len, H.values())), flush=True)
    price_check(H)


if __name__ == '__main__':
    main()
