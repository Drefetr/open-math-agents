"""Physical order checks and small incidence controls for MatchedWiring."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from contact_tables import edge, rank, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph


def matching(lists):
    def go(i, taken):
        if i == len(lists):
            return len(taken)
        return max([go(i+1, taken)] +
                   [go(i+1, taken | {z}) for z in lists[i]-taken])
    return go(0, set())


def projected(blocks):
    # Each entry is one owner's family of blockers restricted to B.
    ways = [[set(a) for a in product(*row)] for row in blocks]
    cost = min(matching(a) for a in product(*ways))
    # Direct cancellation: skip an owner or hit all of its blockers.
    points = set().union(*(e for row in blocks for e in row))
    assert cost == min(len(hit)+sum(any(not hit & e for e in row)
                                    for row in blocks) for hit in subs(points))
    return cost


def physical(rng, independent):
    X, B = {0, 1}, {2, 3, 4}
    D = {5, 6}
    H = graph(8, [(0, 2), (1, 3)])
    if not independent:
        edge(H, 2, 4)
        edge(H, 0, 4)
    # All owner neighbours in B, singleton packets suffice.
    for i, j in combinations(H, 2):
        if i in X and j not in B or {i, j} <= D or {i, j} <= B:
            continue
        common = H[i] & H[j]
        if rng.random() < .33 and not any(H[v] & common for v in common):
            edge(H, i, j)
    f = conflicts(H)
    good = [s for s in subs(H) if not any(u <= s for u in f)]
    clear = [s for s in good if not s & D]
    p = 2
    c = max(max(map(len, good)), p+max(map(len, clear)))
    Y = rng.choice([set(), set(), {7}, {5}, {0}, {3}])
    out = {v: H[v]-Y for v in H if v not in Y}
    L, R = {2}, {3, 4}-Y
    new = [frozenset([x, y]) for x in L for y in R
           if y not in out[x] and not out[x] & out[y]]
    for x, y in new:
        edge(out, x, y)
    assert all(not out[x] & out[y] for x, y in new)
    q, strict = 0, False
    for T in clear:
        if T & Y or any(e <= T for e in new):
            continue
        rows = [[(u-{x}) & B for u in f if x in u and u-{x} <= T] for x in X-T]
        nu = projected(rows)
        strict |= nu < matching([H[x] & T & B for x in X-T])
        q = max(q, nu)
        assert len(T)+len(X-T)-nu <= c-p
    for E in [{0}, {1}]+[set()]*(len(X)-q):
        z = max(out)+1
        out[z] = set()
        for v in (D | E)-Y:
            edge(out, z, v)
    assert len(out) == len(H)+p+len(X)-q-len(Y)
    bans = conflicts(out)
    assert max(len(T) for T in subs(out) if not any(u <= T for u in bans)) <= c
    return bool(new), strict, q < len(X), bool(Y)


def overlap(rng):
    t = rng.randint(3, 7)
    y = rng.randrange((t+1)//2)
    k = t-y
    s = rng.randint(y+1, k)
    # Plant a matching, then add arbitrary shared candidates and tips.
    lists = [{i} | {j for j in range(t+2) if rng.random() < .22} for i in range(t)]
    L = set().union(*lists[:s])
    tips = lists+[{i for i in range(t+2) if rng.random() < .3}]
    F = {e for tip in tips for e in combinations(sorted(tip), 2)}
    def value(i):
        return i*(k-i)+Fraction(i*i-s*i, 2*s)
    low = min(value(s-y), value(k))
    count = 0
    for P in combinations(range(t+2), k):
        if any((u in L) != (v in L) and (u, v) not in F for u, v in combinations(P, 2)):
            continue
        if matching([a & set(P) for a in lists]) != k:
            continue
        i = len(L.intersection(P))
        assert i >= s-y
        assert len(F.intersection(combinations(P, 2))) >= value(i) >= low
        count += 1
    return count


def switches(m):
    h = graph(m+1, [(i, m) for i in range(m)])
    def tree(points):
        if len(points) == 1:
            return
        a, b = len(h), len(h)+1
        h[a], h[b] = {b}, {a}
        for v, part in [(a, points[::2]), (b, points[1::2])]:
            for z in part:
                edge(h, z, v)
            tree(part)
    tree(list(range(m)))
    assert triangle_free(h)
    for S in subs(range(m)):
        assert rank(h, (set(h)-set(range(m))) | S, S) == m


def cut_example():
    # A small list test. Large m is used only for the symbolic order comparison.
    sides = [{0, 1}, {2, 3}]
    lists = [{(i, j) for j in range(4) if i != j} for i in range(4)]
    B = set().union(*lists)
    F = {frozenset([(i, j), (j, i)]) for i, j in combinations(range(4), 2)}
    for i, j in combinations(range(4), 2):
        assert any(frozenset([x, y]) in F for x in lists[i] for y in lists[j])
    best = 0
    for S in subs(B):
        if any(frozenset([x, y]) not in F for x in S for y in S
               if x[0] in sides[0] and y[0] in sides[1]):
            continue
        best = max(best, matching([row & S for row in lists]))
    assert best == 2


if __name__ == "__main__":
    rng = Random(151)
    results = [physical(rng, i % 2) for i in range(100)]
    totals = list(map(sum, zip(*results)))
    print("100 installations: cut edges, strict projections, discounts, deletions", totals)
    assert all(totals)
    n = sum(overlap(rng) for _ in range(100))
    assert n > 0
    print("overlapping-list matched sets checked:", n)
    for m in range(2, 8):
        switches(m)
    cut_example()
    print("switch and pairwise separation checks passed")
