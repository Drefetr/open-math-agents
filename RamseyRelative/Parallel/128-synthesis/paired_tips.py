"""Checks for PairedTips. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations
from math import factorial, perm
from random import Random
from packet_blocks import cycle, template
from record_splits import e, pairs, conflicts
from target_rows import moves

rng = Random(328)


def no_charge(free, a, b, own=(), across=()):
    # own, across are group IDs occupied by already placed local labels.
    if len(set(own)) < len(own) or set(own) & set(across):
        return Fraction(0)
    available = sum(free)-sum(free[i] for i in own)
    ways = Counter({(0, 0): 1})
    for i, size in enumerate(free):
        if not size or i in own or i in across:
            continue
        add = Counter()
        for (count, total), w in ways.items():
            if count < a:
                add[count+1, total+size] += w*size
        ways.update(add)
    good = sum(w * perm(available-total, b) for (j, total), w in ways.items()
               if j == a)
    return Fraction(factorial(a)*good, perm(sum(free), a+b))


def estimate(slots, local, prefix):
    placed = dict(zip(prefix, slots))
    free = [slots[len(prefix):].count(i) for i in range(max(slots)+1)]
    total = Fraction()
    for l, b in local:
        own = [placed[i] for i in l if i in placed]
        across = [placed[i] for i in b if i in placed]
        total += 1-no_charge(free, len(l)-len(own), len(b)-len(across),
                             own, across)
    return total


def balanced():
    for slots in [(0, 0, 0, 1, 1, 1), (0, 0, 1, 1, 2, 3),
                  (0, 0, 0, 1, 1, 2)]:
        n = len(slots)
        labels = set(range(n))
        l = [{i for i in labels if rng.random() < .29} for _ in range(10)]
        arcs = [(i, j) for i, j in combinations(range(10), 2) if rng.random() < .5]
        local = [(s, set().union(*(l[j] for u, j in arcs if u == i))-s)
                 for i, s in enumerate(l)]
        total = Counter()
        count = Counter()
        for p in permutations(range(n)):
            group = dict(zip(p, slots))
            # Test the physical paths directly, counting tails once.
            z = {i for i, s in enumerate(l) if len({group[x] for x in s}) < len(s)}
            z.update(i for i, j in arcs if any(x != y and group[x] == group[y]
                                               for x in l[i] for y in l[j]))
            assert all(group[x] != group[y] for i, j in arcs if i not in z and j not in z
                       for x in l[i] for y in l[j] if x != y)
            for k in range(n+1):
                total[p[:k]] += len(z)
                count[p[:k]] += 1
        prefix = ()
        while len(prefix) < n:
            options = [prefix+(i,) for i in labels-set(prefix)]
            for key in [prefix]+options:
                assert estimate(slots, local, key) == Fraction(total[key], count[key])
            prefix = min(options, key=lambda key: estimate(slots, local, key))
        assert total[prefix] <= estimate(slots, local, ())
    print("Balanced costs and conditional choices passed")


def shared():
    req, kept = template()
    labels = set(range(8))
    edge_set = cycle(17, [1, 2, 4, 8])
    tri = conflicts(set(range(17)), edge_set)
    assert not list(moves(tri, set()))
    # Every pair has a common supported edge. Unrelated groups
    # may interact via index edges across two blocks.
    ext, graph, bases = set(), set(), {}
    for j, ab in enumerate(combinations(range(8), 2)):
        ext.update((j, k) for k in range(17))
        graph.update(e((j, a), (j, b)) for a, b in edge_set)
        bases[ab] = [(j, 0), (j, 1)]
        graph.update(e(i, w) for i in ab for w in bases[ab])
    first, last = bases[0, 1][0][0], bases[6, 7][0][0]
    graph.update(e((first, j), (last, j)) for j in range(17))
    for i in labels:
        ext.add(("w", i))
        graph.add(e(i, ("w", i)))
    old = conflicts(ext | labels, graph)
    out = {w for w in graph if w <= ext}
    sites, rows = {}, {}
    for group in (0, 1):
        ids = {v: ("s", group, v) for v in req}
        out.update(e(ids[u], ids[v]) for u, v in kept)
        for v, selected in req.items():
            name = ids[v]
            users = sites[name] = {4*group+i for i in selected}
            row = rows[name] = {("w", i) for i in users}
            for (a, b), ends in bases.items():
                if a in users or b in users:
                    row.add(ends[0 if a in users else 1])
            assert not any(w in graph for w in pairs(row))
            out.update(e(name, u) for u in row)
    final = conflicts(ext | sites.keys(), out)
    assert all(w in final for w in out if w & sites.keys())
    for w in old:
        if w <= ext:
            assert w in final
        for name, users in sites.items():
            if users & w:
                assert rows[name] & w
    for ab, ends in bases.items():
        for r in (ends, ends[:1], ends[1:]):
            for s in (ends, ends[:1], ends[1:]):
                assert set(r) & set(s) or e(r[0], s[0]) in graph
    print("Shared targets, bare site contacts and joint projection passed")


def tickets():
    for _ in range(180):
        q = rng.randrange(1, 6)
        h = [rng.randrange(2*q+2) for _ in range(15)]
        left = [i+1 for i in h]
        used = Counter()
        while any(left):
            names = [i for i, j in enumerate(left) if j]
            group = rng.sample(names, rng.randint(1, len(names)))
            used.update(pairs(group))
            for i in group:
                left[i] -= 1
        assert sum(used.values()) <= (q+1)*len(used)+len(h)*sum(
            max(0, k-q) for k in h)
    print("Nonuniform repeated tickets passed")


if __name__ == "__main__":
    balanced()
    shared()
    tickets()
