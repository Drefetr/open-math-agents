"""Small exact regressions for ConditionalShadows.md."""
from itertools import combinations, permutations, product
from cut_rewiring import edge, conflicts, powers, safe, rank
from private_cuts import graph
from far_schedules import run


def rooted(v, e):
    n = graph(v, e)[0]
    for a in v:
        for u, b in combinations(n[a], 2):
            if b not in n[u]:
                continue
            for w in n[u] & n[b] - {a}:
                for x, y in product(n[u] & n[w] - n[a], n[b] & n[w] - n[a]):
                    assert len({a, u, b, w, x, y}) == 6
                    yield a, frozenset((u, b, w)), frozenset((x, y))


def project(v, bad, a):
    raw = {c-a for c in bad}
    assert frozenset() not in raw
    minimal = {c for c in raw if not any(d < c for d in raw)}
    d = set().union(*(c for c in minimal if len(c) == 1))
    return v-a-d, {c for c in minimal if len(c) >= 2}


def shadow(w, rows):
    return {edge(x, y) for c in rows if c <= w for x, y in combinations(c, 2)}


def check(v, e):
    bad = conflicts(v, e)
    orig = set(safe(v, e))
    rec = list(rooted(v, e))
    count = fails = 0
    for a in orig:
        avail, rows = project(v, bad, a)
        for w in powers(avail):
            h = shadow(w, rows)
            _, tri, marks = graph(w, h)
            exact = not (marks & rows)
            assert exact == (set(safe(w, h)) == {t for t in powers(w) if a | t in orig})
            if not exact:
                assert any(p in a and c <= w and tips <= w | a for p, c, tips in rec)
                fails += 1
            if len(a) == 1 and w == avail:
                assert exact == (not any(p in a for p, _, _ in rec))
            count += 1
    return count, fails


def covers(v, e, a, pairs):
    # Construct all short-witness records once, then rebuild at every deletion.
    avail, rows = project(v, conflicts(v, e), a)
    fixed = set().union(*map(set, pairs))
    assert fixed <= avail
    ground = avail-fixed
    witnesses = {edge(i, j): [c for c in rows if {i, j} <= c]
                 for i, j in combinations(avail, 2)}
    records = set()

    def add(legs):
        for choice in product(*(witnesses[edge(*leg)] for leg in legs)):
            records.add(frozenset().union(*choice) & ground)

    for i, j, k in combinations(avail, 3):
        legs = [(i, j), (j, k), (k, i)]
        if any(edge(*leg) in rows for leg in legs):
            add(legs)
    for i, j in pairs:
        for k in range(3):
            for mid in permutations(avail-{i, j}, k):
                add(list(zip((i,)+mid, mid+(j,))))
    for p, q in combinations(pairs, 2):
        for (i, j), (k, l) in product(permutations(p), permutations(q)):
            add([(i, k), (j, l)])
            for w in avail-{j, l}:
                add([(i, k), (j, w), (w, l)])
    for triple in combinations(pairs, 3):
        for (i, j), (k, l), (b, c) in product(*map(permutations, triple)):
            add([(j, k), (l, b), (c, i)])
    assert all(len(c) <= 5 for c in records)
    for cut in powers(ground):
        w = avail-cut
        h = shadow(w, rows)
        exact = conflicts(w, h) == {c for c in rows if c <= w}
        win = all(c & cut for c in records)
        for order in permutations(pairs):
            assert win == (exact and run(w, h, order))
        if win:
            assert rank(w, h) <= rank(v, e)-len(a)
            assert run(w, h, pairs, True)
    return records


def fan(m):
    v = set(range(2+4*m))
    e = set()
    for i in range(m):
        u, b, x, y = range(2+4*i, 6+4*i)
        for t in [(0, u, b), (1, u, b), (1, u, x), (1, b, y)]:
            e.update(edge(*p) for p in combinations(t, 2))
    roots = [c for p, c, _ in rooted(v, e) if p == 0]
    assert len(roots) == m and all(1 in c for c in roots)
    w, rows = project(v, conflicts(v, e), {0})
    assert conflicts(w-{1}, shadow(w-{1}, rows)) == {c for c in rows if 1 not in c}
    return v, e


def adjacent(v, e):
    n, _, marks = graph(v, e)
    assert e == marks and not list(rooted(v, e))
    for i in v:
        for l in range(1, len(v)):
            j = {x for x in n[i] if len(n[x] & n[i]) >= l}
            tips = set().union(*(n[x] & n[y] for x, y in combinations(j, 2) if y in n[x]))
            assert all(len(n[t] & n[i]) >= l for t in tips-{i})


if __name__ == '__main__':
    v, e = fan(1)
    assert covers(v, e, {0}, []) == {frozenset(v-{0})}
    print('Six-point records, restrictions and failures:', check(v, e), check(v, e | {edge(4, 5)}))
    # Both additional tips become selected roots. The triangle of pairs survives.
    assert covers(v, e, {0, 4, 5}, []) == {frozenset({1, 2, 3})}
    # A single common deletion can pay for realization and matching distance.
    rec = covers(v | {6, 7}, e | {edge(6, 1), edge(1, 7)}, {0}, [(6, 7)])
    assert frozenset({1}) in rec and all(1 in c for c in rec)
    for m in (2, 5, 12):
        fan(m)
    v = set(range(8))
    e = {edge(x, y) for x, y in combinations(v, 2) if x % 3 != y % 3}
    adjacent(v, e)
    print('Complete tripartite restrictions and failures:', check(v, e))
    covers(v | {8, 9}, e, {0}, [(1, 8), (2, 9)])
    print('Joint covers, shared payments and adjacent roots passed.')
