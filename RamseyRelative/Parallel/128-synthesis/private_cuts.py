"""Finite checks for PrivateCuts.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import edge, powers, conflicts, safe
from marked_chords import ring


def graph(v, e):
    n = {a: set() for a in v}
    for a, b in e:
        n[a].add(b)
        n[b].add(a)
    tri = set()
    for a, b in e:
        common = n[a] & n[b]
        assert all(not n[t] & common for t in common)
        tri.update(frozenset((a, b, t)) for t in common)
    marked = {p for p in e if set.intersection(*(n[a] for a in p))}
    return n, tri, marked


def move(e, x, y, f):
    out = set(e)
    for a in f:
        out.symmetric_difference_update([edge(a, x), edge(a, y)])
    return out


def projections(v, e, pairs):
    n, tri, marks = graph(v, e)
    bad = conflicts(v, e)
    cap = max(map(len, safe(v, e)))
    tests = doubles = cuts = 0
    for x, y in pairs:
        w = v - {x, y}
        a, b = n[x] & w, n[y] & w
        d, priv = a & b, a ^ b
        ties = {edge(i, j) for i in a-d for j in b-d if j in n[i]}
        common = {}
        for i in d:
            if (edge(i, x) in marks) != (edge(i, y) in marks):
                neighbours = n[i] & priv
                common[i] = min(neighbours)
                ties.update(edge(r, s) for r, s in combinations(neighbours, 2))
        internal = {p for p in e if p <= a-d or p <= b-d}
        sole = {p for p in internal if not set.intersection(w, *(n[i] for i in p))}
        old = [t for t in powers(w) if len(t) >= cap-1 and not any(u <= t for u in bad)]
        for t in old:
            if len(t) != cap:
                continue
            lists = [[u-{z} for u in bad if z in u and u-{z} <= t] for z in (x, y)]
            if any(u in lists[1] for u in lists[0]):
                continue
            reps = []
            for items in lists:
                u = min(items, key=sorted)
                if u in internal-sole:
                    ties.add(u)
                reps.append(min(u & priv) if u & priv else common[min(u)])
            if reps[0] != reps[1]:
                ties.add(edge(*reps))
        for f in powers(priv):
            if any(len(p & f) == 1 for p in ties):
                continue
            out = move(e, x, y, f)
            adj, newtri, newmarks = graph(v, out)
            split = {p for p in internal if len(p & f) == 1}
            assert len(newmarks) <= len(marks)
            assert len(newtri) == len(tri)-len(split)
            cuts += bool(split)
            tests += 1
            newbad = newtri | (out-newmarks)
            assert all(p in newbad for p in bad if p <= w)
            for t in old:
                if len(t) == cap:
                    assert all(any(u <= t | {z} for u in newbad) for z in (x, y))
                elif not any(u <= t | {x, y} for u in newbad):
                    doubles += 1
                    record = {p for p in internal if p <= t}
                    assert record and record <= split-sole
                    for p in record:
                        for i in p:
                            owner = x if x in adj[i] else y
                            assert adj[i] & adj[owner] & (w-t)
    return tests, cuts, doubles


def exact_exchanges():
    # Pivots 0,1. The triangle 023 has alternate supports 4,5 on 23,03.
    v = set(range(8))
    e = {edge(a, b) for a, b in [(0, 1), (0, 2), (0, 3), (2, 3), (4, 2),
                                 (4, 3), (5, 0), (5, 3), (4, 6), (5, 7), (1, 6)]}
    n, tri, marks = graph(v, e)
    cap = max(map(len, safe(v, e)))
    total = 0
    for x, y in combinations(v, 2):
        a = n[x] - n[y] - {y}
        b = n[y] - n[x] - {x}
        d = n[x] & n[y]
        for f in powers(a | b):
            if any(n[u] & d for u in f):
                continue
            if any((u in f) != (z in f) for u in a for z in b if z in n[u]):
                continue
            if any(p <= f and (p <= a or p <= b) for p in e):
                continue
            if not any(len(p & f) == 1 and (p <= a or p <= b) for p in e):
                continue
            out = move(e, x, y, f)
            bad = conflicts(v, out)
            assert all(edge(y if u in a else x, u) in bad for u in f)
            for t in safe(v, out):
                if len(t) <= cap:
                    continue
                assert len(t & {x, y}) == 1 and len(t) == cap+1
                z = next(iter(t & {x, y}))
                erased = e - {edge(z, u) for u in f}
                assert not any(p <= t for p in conflicts(v, erased))
                total += 1
    print('Single excesses rechecked after erasure:', total)
    assert total


def connected():
    # x,y,d,a,a',b',b. One attachment per designated edge.
    e = {edge(a, b) for a, b in [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5),
                                 (5, 6), (0, 3), (0, 4), (1, 5), (1, 6), (2, 3), (2, 6)]}
    k = 7
    for p in sorted(e - {edge(0, 1), edge(0, 2), edge(1, 2), edge(4, 5)}, key=sorted):
        a, b = sorted(p)
        u, z = [b, *range(k, k+4)], list(range(k+4, k+9))
        for j in range(5):
            e.update([edge(u[j], u[j-1]), edge(z[j], z[j-1]), edge(a, u[j]),
                      edge(k+9, z[j]), edge(u[j], z[j]), edge(u[j], z[j-1])])
        k += 10
    e.update(edge(i, i+k-3) for i in range(3, k))
    v = set(range(2*k-3))
    n, tri, marks = graph(v, e)
    assert n[0] & n[1] == {2}
    priv = (n[0] ^ n[1]) - {0, 1}
    reached = {3}
    while True:
        more = set.union(*(n[a] for a in reached)) & priv - reached
        if not more:
            break
        reached |= more
    assert reached == priv
    raw = graph(v, e-{edge(0, 1)})[2]
    assert edge(0, 2) in raw and edge(1, 2) in raw
    out = move(e, 0, 1, {3})
    _, t, m = graph(v, out)
    assert len(t) < len(tri) and len(m) == len(marks)
    final = out-{edge(0, 1)}
    assert edge(0, 2) in final-graph(v, final)[2]
    print('Connected private graph:', len(priv), 'points, triangles', len(tri), 'to', len(t))


if __name__ == '__main__':
    v, e = ring(True)
    print('Assignments, cuts, double failures:', projections(v, e, combinations(v, 2)))
    # Persistent middle edge of 2-3-4-5. Guards 2,5 and the extra tip 6 have leaves.
    e = {edge(0, j) for j in range(2, 6)}
    e.update(edge(a, b) for a, b in [(2, 3), (3, 4), (4, 5), (3, 6), (4, 6),
                                     (2, 7), (5, 8), (6, 9)])
    counts = projections(set(range(10)), e, [(0, 1)])
    assert counts[2] > 0
    print('Guarded path:', counts)
    exact_exchanges()
    connected()
