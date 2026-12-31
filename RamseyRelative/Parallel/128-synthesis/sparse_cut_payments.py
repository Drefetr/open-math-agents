"""Small finite checks for SparseCutPayments, with original witnesses frozen."""
from itertools import combinations
from random import Random
from cut_rewiring import conflicts, edge, powers, rank

M = [0, 2, 5, 8, 13]


def cover(fam):
    return min((x for x in powers(set().union(*fam))
                if all(x & f for f in fam)), key=len)


def trial(s, t, edges, p, h, outside=frozenset()):
    vertices = s | t | outside
    bad = conflicts(vertices, edges)
    ok = lambda x: not any(f <= x for f in bad)
    assert ok(s) and ok(t)
    cap = rank(vertices, edges)
    d = 2*cap-len(s)-len(t)
    D = d+h
    arcs = set()
    deleted = set()
    paid = False
    maximum = 0
    for v, e in [(s, t), (t, s)]:
        def blockers(a, b):
            return {f-a for f in bad if f <= a | b and f & a}

        counts = dict.fromkeys(v, 0)
        rem = e.copy()
        while True:
            for u in sorted(v):
                fam = blockers({u}, rem)
                if len(cover(fam)) >= p:
                    break
            else:
                break
            for f in list(fam):
                if len(cover(fam-{f})) >= p:
                    fam.remove(f)
            pts = set().union(*fam)
            assert len(cover(fam)) == p and len(pts) <= 2*p
            counts[u] += 1
            rem -= pts
        for x in powers(v):
            if any(f <= x for f in edges):
                continue
            c = len(cover(blockers(x, e)))
            assert c == min(len(y) for y in powers(e) if ok((e-y) | x))
            assert c >= p*sum(counts[i] for i in x)
            paid |= c > D + len(x)
        maximum = max(maximum, *counts.values())
        if not paid:
            for j in range(1, max(counts.values())+1):
                layer = {i for i in v if counts[i] >= j}
                a = D//(j*p-1)
                if a < len(M):
                    assert len(layer) <= M[a]
            if D//(p-1) < len(M):
                assert len(e-rem) <= 2*p*sum(M[D//(j*p-1)]
                                            for j in range(1, D+2))
        deleted.update(e-rem)
        for i in v:
            arcs.update((i, j) for j in cover(blockers({i}, rem)))

    live = (s | t)-deleted
    graph = {edge(i, j) for i, j in arcs if {i, j} <= live}
    assert graph <= edges
    assert all(any(a <= f for a in graph) for f in bad if f <= live)
    assert all(sum(i == u and j in live for i, j in arcs) < p for u in live)
    alpha = max(len(x) for x in powers(live) if not any(a <= x for a in graph))
    assert alpha <= cap
    def match(left, right):
        if not left:
            return 0
        i = min(left)
        rest = left-{i}
        return max([match(rest, right)] + [1+match(rest, right-{j})
                   for j in right if edge(i, j) in graph])
    assert match(s & live, t & live) == len(live)-alpha
    return paid, maximum


if __name__ == '__main__':
    a, b = set(range(4)), set(range(4, 8))
    assert trial(a, b, {edge(i, i+4) for i in a}, 2, 0) == (False, 0)
    assert trial(a, b, {edge(i, j) for i in a for j in b}, 2, 0) == (True, 2)
    assert trial(a, b, {edge(i, j) for i in a for j in b}, 2, 3) == (False, 2)
    # A tip outside both sides keeps the crossing pair marked.
    assert trial({0}, {1}, {edge(*z) for z in combinations(range(3), 2)},
                 2, 0, {2}) == (False, 0)
    rng = Random(151)
    outcomes = set()
    for _ in range(80):
        graph = {edge(*z) for z in combinations(range(8), 2) if rng.random() < .42}
        if any(all(edge(*z) in graph for z in combinations(q, 2))
               for q in combinations(range(8), 4)):
            continue
        bad = conflicts(a | b, graph)
        def thin(x):
            return max((y for y in powers(x) if not any(f <= y for f in bad)),
                       key=len)
        s, t = thin(a), thin(b)
        for p in [2, 3]:
            outcomes.add(trial(s, t, graph, p, 0, (a | b)-(s | t))[0])
    assert outcomes == {True, False}
    print("Sparse cut payments passed")
