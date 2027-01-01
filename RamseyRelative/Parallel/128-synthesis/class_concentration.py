"""Direct finite checks of ClassConcentration. Standard library only."""
from itertools import combinations, product
from random import Random
from collections import Counter
from candidate_reset import safe, compatible
from contact_tables import add, edge, subs
from exterior_rows import conflicts
from heavy_wiring import graph
from matched_wiring import matching


def attach(base, rows):
    out = {v: base[v].copy() for v in base}
    for row in rows:
        x = add(out)
        for v in row:
            edge(out, x, v)
    return out


def sizes(g):
    return sorted(Counter(frozenset(v) for v in g.values()).values(), reverse=True)


def table(g, W):
    # The added sites are independent. Count every compatible site using
    # actual output forbidden sets, including all recovered supports.
    f = conflicts(g)
    outside = set(g)-W
    assert all(len(e & outside) <= 1 for e in f)
    return {s: len(s)+sum(safe(s | {v}, f) for v in outside)
            for s in subs(W) if safe(s, f)}


def projection(g, N, rng):
    F = {x: set() for x in N[0]}
    U = N[0] | N[1]
    for e in conflicts(g):
        if not e <= U:
            continue
        for roles in product(*[[(i, x) for i in (0, 1) if x in N[i]] for x in e]):
            left, right = [[x for j, x in roles if i == j] for i in (0, 1)]
            x, y = rng.choice(list(product(left, right)))
            F[x].add(y)
    for i, j in [(0, 1), (1, 0)]:
        for x in N[i]:
            if g[x] & N[i]:
                continue
            for y in g[x] & N[j]:
                if i:
                    F[y].add(x)
                else:
                    F[x].add(y)
    return F


def check(base, N, w, X, stats):
    W = set(base)
    g = attach(base, [row for i, row in enumerate(N) for _ in range(w[i])])
    A = set(g)-W
    h = list(map(len, X))
    J = set().union(*(row-x for row, x in zip(N, X)))
    bans = conflicts(g)
    assert safe(J, bans)
    for row, x in zip(N, X):
        assert all(g[z] & row or not g[z] & J for z in row-x)
    old = table(g, W)
    c = max(old.values())
    d = c-max(len(s)+len(A) for s in old if safe(s | A, bans))
    r = list(map(min, h, w))
    m = d+sum(w)-sum(h)
    if m < 0:
        return

    def output(counts, n):
        return attach(base, [N[i] for i, a in enumerate(counts) for _ in range(a)]+[J]*n)

    G = output(r, m)
    assert len(G)-len(g) == d-sum(h)+sum(r)
    assert max(table(G, W).values()) <= c
    stats['installations'] += 1
    stats['overlap'] += bool(N[0] & N[1])
    stats['marked'] += any(len(e) == 3 for e in bans)
    stats['gain'] += len(G) > len(g)
    if d or r != h or m != max(w):
        return
    for j, a in enumerate(r):
        if not a:
            continue
        lower = r.copy()
        lower[j] -= 1
        changed = output(lower, m+1)
        for T, value in table(changed, W).items():
            if value <= c:
                continue
            blocked = [i for i, row in enumerate(N) if not compatible(g, row, T)]
            assert j in blocked and compatible(g, J, T)
            removed = set().union(*(X[i] for i in blocked))
            assert removed <= T and len(removed) == sum(h[i] for i in blocked)
            restored = (T-removed) | A
            assert len(restored) == c and safe(restored, bans)
            for x in removed:
                assert not safe(restored | {x}, bans)
            stats['tight witnesses'] += 1


def random_checks(rng, stats):
    base = graph(5, [])
    for x, y in combinations(base, 2):
        if rng.random() < .45 and all(not base[v] & base[x] & base[y]
                                      for v in base[x] & base[y]):
            edge(base, x, y)
    rows = [set(s) for s in subs(base) if s and all(
        not base[x] & base[y] & s for x, y in combinations(s, 2) if x in base[y])]
    N = rng.sample(rows, 2)
    w = sorted([rng.randint(1, 2) for _ in N], reverse=True)
    g = attach(base, N)
    F = projection(g, N, rng)
    # Section 4. Test every actual excess of the one-point transfer.
    B = set().union(*F.values())
    J = N[0] | (N[1]-B)
    W = set(base)
    old = attach(base, [N[0]]*w[0]+[N[1]]*w[1])
    cap_table = table(old, W)
    c = max(cap_table.values())
    bans = conflicts(old)
    A = set(old)-W
    d = c-max(len(s)+len(A) for s in cap_table if safe(s | A, bans))
    changed = attach(base, [J]*(w[0]+1)+[N[1]]*(w[1]-1))
    for R, val in table(changed, W).items():
        if val <= c:
            continue
        assert len(R)+w[0] == c and compatible(old, J, R)
        assert not compatible(old, N[1], R)
        T = R | set(range(len(W), len(W)+w[0]))
        assert safe(T, bans)
        v = max(old)
        sets = [(e-{v}) & B for e in bans if v in e and e-{v} <= T]
        assert sets and all(sets)
        assert all(len(set(x)) >= w[1]+d for x in product(*sets))
        stats['endpoint witnesses'] += 1
        stats['positive deficit endpoints'] += d > 0
    covers = []
    for left in subs(N[0]):
        right = set().union(*(F[x] for x in N[0]-left))
        if any(F[x] <= right for x in left):
            continue
        covers.append((left, right))
        check(base, N, w, [left, right], stats)
    assert matching(list(F.values())) == min(len(x)+len(y) for x, y in covers)
    cost = min(max(0, len(x)-w[0])+max(0, len(y)-w[1]) for x, y in covers)
    assert cost == min(matching([F[x]-B for x in N[0]-A])
                       for A in subs(N[0]) if len(A) <= w[0]
                       for B in subs(N[1]) if len(B) <= w[1])


def controls(t, s, q):
    Q, X, Y = set(range(q)), set(range(q, q+s)), set(range(q+s, q+2*s))
    base = graph(q+2*s, list(product(X, Y)))
    g = attach(base, [Q | X]*t+[Q | Y]*t)
    c = max(table(g, set(base)).values())
    assert c == max(2*t, q+s)
    m = c-s
    out = attach(base, [Q | X]*m+[Q | Y]*s)
    assert max(table(out, set(base)).values()) == c
    if q == t:
        assert len(g) == len(out) and sizes(out) > sizes(g)
    else:
        assert len(out)-len(g) == q-t > 0


if __name__ == "__main__":
    rng, stats = Random(151), Counter()
    for _ in range(120):
        random_checks(rng, stats)
    print(dict(stats))
    assert all(stats[x] for x in ['marked', 'overlap', 'gain', 'tight witnesses'])
    controls(2, 2, 3)
    controls(3, 2, 3)
    print("Positive gain and lexicographic tie passed")
