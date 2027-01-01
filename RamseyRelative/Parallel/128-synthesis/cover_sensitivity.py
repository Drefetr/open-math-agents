"""Finite tests for CoverSensitivity. Uses only the standard library."""
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets
from omission_schedule import independent

rng = Random(151)


def mass(w, a):
    return sum(w[x] for x in a)


def cover(w, v, f):
    return min(mass(w, s) for s in subsets(v) if safe(v-s, f))


def repair():
    # Low points are pairs of labels. Two disjoint pairs make a
    # triangle record with the unique remaining label. Each deletion
    # cover picks all low points containing the deleted label.
    k = 5
    low = list(combinations(range(k), 2))
    labels = [10+i for i in range(k)]
    v = set(range(16))
    f = set()
    for a, b in combinations(range(10), 2):
        rest = set(range(k))-set(low[a])-set(low[b])
        if len(rest) == 1:
            i, = rest
            f.add(frozenset((a, b, labels[i])))
    f.add(e(15, labels[0]))
    c = [{a for a in range(10) if i in low[a]} for i in range(k)]
    for i in range(1, k):
        c[i].add(15)
    h = {x for x in v if sum(x in row for row in c) >= 4}
    assert h == {15}
    for i in range(k):
        assert all(edge & (c[i] | {labels[i]}) for edge in f)
    for _ in range(50):
        # Weight units 1/13, including zero weights.
        w = [rng.randrange(12) for _ in v]
        clones = {x: {(x, j) for j in range((k*w[x]+12)//13)}
                  for x in range(10)}
        matchings = []
        for i, row in enumerate(c):
            left = [edge for edge in f if not edge & (row | h)]
            assert all(labels[i] in edge for edge in left)
            edges = [edge-set(labels) for edge in left]
            assert all(len(edge) == 2 and all(edge & c[j] for j in range(k)
                       if j != i) for edge in edges)
            expanded = [(x, y) for a, b in edges for x in clones[a]
                        for y in clones[b]]
            rng.shuffle(expanded)
            used, m = set(), set()
            for x, y in expanded:
                if x not in used and y not in used:
                    m.add(e(x, y))
                    used.update((x, y))
            extra = {x for x in clones if clones[x] <= used}
            assert k*mass(w, extra) <= 2*len(m)*13
            assert all(edge & (row | h | extra) for edge in f)
            matchings.append(m)
        union = set().union(*matchings)
        assert sum(map(len, matchings)) == len(union)
        for m in matchings:
            endpoints = set().union(*m)
            assert {edge for edge in union if edge <= endpoints} == m
    print("weighted induced-matching systems", 50)


def output():
    # Form actual pentagon replacements. Check all safe excesses
    # using exact savings, allowing frozen and intrinsic rank to differ.
    v = set(range(8))
    q = set(range(8, 13))
    template = {e(i, 8+(i-7)%5) for i in q}
    count = shared = positive = triangles = 0
    for _ in range(90):
        g = set()
        for edge in pairs(v):
            if rng.random() < .42:
                a, b = edge
                common = {x for x in v-edge if e(x, a) in g and e(x, b) in g}
                if independent(common, g):
                    g.add(edge)
        bad = conflicts(v, g)
        old = [a for a in subsets(v) if safe(a, bad)]
        cap = max(map(len, old))
        p = set(rng.sample(sorted(v), rng.randint(1, 3)))
        w = [rng.randrange(10) for _ in v]
        rows = {}
        out = {edge for edge in g if not edge & p} | template
        for i in sorted(q):
            allowed = (v-p)-set().union(*(r for j, r in rows.items()
                                           if e(i, j) in template))
            rows[i] = rng.choice([r for r in subsets(allowed) if independent(r, g)])
            out.update(e(i, x) for x in rows[i])
        new = conflicts((v-p) | q, out)
        if any(len(edge) == 3 for edge in bad):
            triangles += 1
        for sel in combinations((v-p) | q, cap+1):
            sel = set(sel)
            if not safe(sel, new):
                continue
            k = sel & q
            assert k and independent(k, template) and safe(sel-k, bad)
            region = v-set().union(*(rows[i] for i in k))
            assert sel-k <= region-p
            m = min(mass(w, a) for a in old if len(a) >= cap+1-len(k))
            tau = cover(w, region, bad)
            saving = tau-cover(w, region-p, bad)
            rhs = mass(w, region)-tau-m
            assert mass(w, p) <= rhs+saving
            positive += mass(w, p) > rhs
            shared += len(k) >= 2
            count += 1
    assert positive and triangles and shared
    print("excesses, two sites, saving needed, triangle hosts",
          count, shared, positive, triangles)


def sharp():
    # Independent triangle constraints, one unit saved per deletion.
    v = set(range(12))
    w = [1]*12
    f = {frozenset(range(i, i+3)) for i in range(0, 12, 3)}
    assert cover(w, v, f) == 4
    assert all(cover(w, v-{i}, f) == 3 for i in v)


if __name__ == "__main__":
    repair()
    output()
    sharp()
