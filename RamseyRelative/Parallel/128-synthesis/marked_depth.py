"""Finite checks of MarkedDepth.md, using assertions."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, conflicts, safe, powers
from matched_contacts import nb


def marks(v, g):
    return g - {e for e in conflicts(v, g) if len(e) == 2}


def install(v, g, rows, adjacent=False):
    sites = list(range(max(v)+1, max(v)+1+len(rows)))
    f = g | {edge(i, w) for i, row in zip(sites, rows) for w in row}
    if adjacent:
        assert not rows[-1] & rows[-2]
        f.add(edge(*sites[-2:]))
    out = v | set(sites)
    bad = conflicts(out, f)
    assert conflicts(v, g) <= bad
    assert all(not set.intersection(*(nb(f, i) for i in t))
               for t in bad if len(t) == 3)
    assert len(marks(out, f))-len(marks(v, g)) == sum(
        sum(bool(nb(g, w) & r) for w in r) for r in rows)
    return sites, safe(out, f)


def sampled():
    rng = Random(151)
    counts = [0, 0, 0]
    for _ in range(45):
        vertices = set(range(9))
        graph = set()
        for i, j in combinations(vertices, 2):
            common = nb(graph, i) & nb(graph, j)
            if rng.random() < .54 and not any(e <= common for e in graph):
                graph.add(edge(i, j))
        if not marks(vertices, graph):
            continue
        v, g = vertices.copy(), graph.copy()
        k = 3
        for _ in range(k):
            m = marks(v, g)
            z = max(v, key=lambda x: len(nb(m, x)))
            v.remove(z)
            g = {e for e in g if z not in e}
        m = marks(v, g)
        loss = len(marks(vertices, graph))-len(m)
        assert loss >= k*max(len(nb(m, x)) for x in v) and loss > 0
        old = safe(v, g)
        cap = max(map(len, old))
        deficit = {i: cap-max(len(s) for s in old if i in s) for i in v}
        labels = rng.choices(sorted(v), k=k)
        rows = [nb(g, i) for i in labels]
        if nb(m, labels[0]):
            rows[0].remove(min(nb(m, labels[0])))
        sites, choices = install(v, g, rows)
        assert sum(sum(bool(nb(g, w) & r) for w in r) for r in rows) < loss
        for t in choices:
            if len(t) != cap+1:
                continue
            u = t & v
            pos = [j for j, i in enumerate(sites) if i in t]
            assert all(deficit[labels[j]] < len(pos) for j in pos)
            full = {labels[j] for j in pos if j}
            if any(deficit[x] == len(pos)-1 for x in full):
                assert full <= u
                counts[1] += 1
            if not any(edge(i, j) in g for i, j in combinations(labels, 2)) and len(set(labels)) == k:
                restored = (u-(nb(g, labels[0])-rows[0]) if 0 in pos else u) | {labels[j] for j in pos}
                assert restored in old and len(restored) >= len(u)
                counts[2] += 1
            counts[0] += 1
    assert all(counts)
    return counts


def ordered():
    count = 0
    for k in range(2, 7):
        for s in range(k-1):
            a = list(range(1, s+1))+[k-1]*(k-s)
            for pos in powers(range(k)):
                if pos and all(a[i] < len(pos) for i in pos):
                    assert len(pos) == k
                    count += 1
    return count


def boundary(a, k):
    # Complete bipartite graph. The two points on the small side have
    # deficit a. The graph is a test of decoding, below Ramsey order.
    v = set(range(a+4))
    bank = v-{0, 1}
    g = {edge(i, j) for i in (0, 1) for j in bank}
    outcomes = set()
    for first in powers(bank):
        sites, choices = install(v, g, [bank]*(k-2)+[first, bank-first], True)
        for t in choices:
            if len(t) != len(bank)+1:
                continue
            assert len(t & set(sites[-2:])) == 1
            if t & set(sites[:-2]):
                assert a == k-2 and t & v == {0, 1}
                outcomes.add("deep")
            else:
                assert t & v == bank
                outcomes.add("maximum")
    return outcomes


if __name__ == "__main__":
    print("Excesses, equality runs, independent restorations", sampled())
    print("Ordered profiles", ordered())
    assert boundary(3, 4) == {"maximum"}
    assert boundary(2, 4) == {"maximum", "deep"}
    print("Both boundary outcomes passed")
