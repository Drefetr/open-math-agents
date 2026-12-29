"""Direct local replay with every subset and truth word. Python 3.10+."""
import itertools as it
import sys
from collections import Counter

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def switch():
    V = set(range(13))
    adj = [{u for u in V if (u - v) % 13 in (1, 5, 8, 12)} for v in range(13)]
    E = [set(e) for e in it.combinations(V, 2) if e[0] in adj[e[1]]]
    for x, y in it.combinations(V, 2):
        assert bool(adj[x] & adj[y]) == (x not in adj[y])
    masks = [set(x) for r in range(14) for x in it.combinations(range(13), r)]
    count = [sum(e <= s for e in E) for s in masks]
    assert len(masks) == 8192
    inds = [s for s, e in zip(masks, count) if e == 0]
    assert len(inds) == 183 and max(map(len, inds)) == 4
    tops = [s for s in inds if len(s) == 4]
    assert len(tops) == 39
    X, Y, gap = {6, 8, 10, 12}, {7, 9, 11}, {0, 5}
    assert X in inds and Y in inds and not X & Y
    assert all(adj[v] & X for v in V - X)
    assert {v for v in V - Y if not adj[v] & Y} == gap
    for t in tops:
        assert t & (X | Y)
        assert {v for v in V if not adj[v] & t} == t
    off = [t for t in tops if not t & Y]
    on = [t for t in tops if not t & X]
    assert (len(off), len(on)) == (14, 11)
    assert set.union(*(off + on)) == V
    cases = Counter()
    clean = 0
    for s, e in zip(masks, count):
        if e > 1:
            continue
        f = [t for t in off if not t & s]
        g = [t for t in on if not t & s]
        assert f or g
        cases[bool(f), bool(g)] += 1
        if not s & X or (not e and len(s & X) == 1):
            assert f
        if not s & Y or (not e and len(s & Y) == 1):
            assert g
        if not e and (not s & X or not g):
            assert any(not t & gap for t in f)
            clean += 1
    assert sum(cases.values()) == 599 and clean == 76
    R = {1, 4, 7, 8, 10, 11}
    assert [e for e in E if e <= R] == [{7, 8}, {10, 11}]
    assert all(t & R for t in off + on)
    print("J masks 8192 independent 183 tops 39 pure 14+11")
    print("one-edge rows", sum(cases.values()), "only-off only-on both",
          cases[True, False], cases[False, True], cases[True, True], "clean", clean)
    rows = [{0, 7, 9, 11}, {1, 5, 8, 12}, {2, 6, 8, 12},
            {3, 6, 10, 12}, {4, 6, 8, 10}]
    D = {5, 7, 9, 11}
    assert D in tops and D.isdisjoint(range(5))
    for h, t in enumerate(rows):
        assert t in tops and t & set(range(5)) == {h}
    assert set.union(*rows) == V
    hall = Counter()
    for s in inds:
        if not s & D:
            assert sum(bool(t & s) for t in rows) >= len(s)
            hall[len(s)] += 1
    print("layer zero Hall by size", [hall[x] for x in range(5)])
    for r in range(1, 65):
        assert 15 * 64 * (25**r - 24**r) > 12 * r * 25**r
    print("layer one strict margins 64/64")


def types():
    def path(p, sign):
        return [(x, y, sign ^ (j % 2)) for j, (x, y) in enumerate(zip(p, p[1:]))]

    yield "pentagons", path([0, 1, 2, 3, 4, 0], 0) + path([0, 5, 6, 7, 8, 0], 1)
    yield "four-paths", (path([0, 2, 1], 0) + path([0, 3, 1], 1)
                         + path([0, 4, 5, 1], 0) + path([0, 6, 7, 1], 1))
    for name, matching in [("short", [(0, 1), (2, 3)]),
                           ("long", [(0, 2), (1, 3)])]:
        E = []
        w = 4
        for x, y in it.combinations(range(4), 2):
            p = [x, y]
            if x < 2 <= y:
                p.insert(1, w)
                w += 1
            E.extend(path(p, (x // 2) ^ int((x, y) not in matching)))
        yield name, E


def links(verbose):
    for name, E in types():
        n = 1 + max(max(x, y) for x, y, _ in E)
        pairs = {tuple(sorted((x, y))) for x, y, _ in E}
        assert len(pairs) == len(E) == 10 and sum(i for x, y, i in E) == 5
        assert all(not set(it.combinations(s, 2)) <= pairs
                   for s in it.combinations(range(n), 3))
        assignments = list(it.product(range(2), repeat=n))
        failed = [[] for _ in E]
        for a in assignments:
            bad = [j for j, (x, y, i) in enumerate(E) if a[x] == a[y] == i]
            assert bad
            if len(bad) == 1:
                failed[bad[0]].append(a)
        assert all(failed)
        print(name, "domain", n, "assignments", len(assignments),
              "single failures", list(map(len, failed)))
        for j, (x, y, i) in enumerate(E):
            for a in failed[j]:
                U = {v for v in range(n) if a[v] == i}
                other = set(range(n)) - U
                assert {x, y} <= U
                assert [(u, v) for u, v, s in E if s == i and {u, v} <= U] == [(x, y)]
                assert not any(s != i and {u, v} <= other for u, v, s in E)
                stars = []
                for h in (x, y):
                    row = U - {h}
                    unseen = [{u, v} for u, v, s in E if s != i and not {u, v} & row]
                    assert unseen and all(h in e for e in unseen)
                    assert any(any(s == i and h not in (u, v)
                                   and {u, v} & row and {u, v} & (e - {h})
                                   for u, v, s in E) for e in unseen)
                    stars.append((h, sorted(set.union(*unseen) - {h})))
                if verbose:
                    print(name, (x, y, i), ''.join(map(str, a)), "own", sorted(U),
                          "opposite", sorted(other), "requires", (x, y), "drops", stars)
        exceptions = []
        for r in (1, 2):
            for ids in it.combinations(range(10), r):
                if not any(all(not (a[x] == a[y] == (i ^ (j in ids)))
                               for j, (x, y, i) in enumerate(E)) for a in assignments):
                    exceptions.append(tuple((E[j][0], E[j][1]) for j in ids))
        assert exceptions == ([((0, 1), (2, 3))] if name == "long" else [])
        print("  inversion trials 55 uncorrected", exceptions)


if __name__ == "__main__":
    switch()
    links("--rows" in sys.argv[1:])
