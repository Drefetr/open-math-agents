"""Finite regressions for TargetRows, using only the standard library."""
from itertools import combinations
from random import Random
from record_splits import e, pairs, safe, subsets, conflicts, rank

rng = Random(151)


def triangles(v, edges):
    return {t for t in conflicts(v, edges) if len(t) == 3}


def step(t, f, v, u):
    row = [(i, j, not any(a in f for a in pairs(z)) and
            sum(e(i, j) <= w for w in t) > 1)
           for z in t if v in z for i, j in [tuple(z-{v})]]
    erase, iso = {u}, set()
    while True:
        n = len(erase)+len(iso)
        for a, b, ordinary_shared in row:
            for i, j in ((a, b), (b, a)):
                if i in iso:
                    erase.add(j)
                if i in erase and ordinary_shared:
                    iso.add(j)
        if erase & iso or any(e(v, i) in f for i in erase):
            return None
        if n == len(erase)+len(iso):
            return {e(v, i) for i in erase}


def moves(t, f):
    for z in t:
        for v in z:
            for u in z-{v}:
                m = step(t, f, v, u)
                if m:
                    yield m


def run(v, edges, f):
    edges = edges.copy()
    bad = conflicts(v, edges)
    while True:
        t = triangles(v, edges)
        options = list(moves(t, f))
        if not options:
            break
        edges -= rng.choice(options)
    assert f <= edges
    if not any(a <= z for a in f for z in t):
        final = conflicts(v, edges)
        assert all(any(w <= z for w in final) for z in bad | f)
    return t, edges


def small():
    count = 0
    for _ in range(300):
        v = set(range(7))
        edges = {a for a in pairs(v) if rng.random() < .55}
        if any(all(a in edges for a in pairs(z)) for z in combinations(v, 4)):
            continue
        f = {a for a in edges if rng.random() < .3}
        t = triangles(v, edges)
        stable = [r for r in subsets(t) if not any(moves(r, f))]
        records = [frozenset().union(*r) for r in stable
                   if any(a <= z for a in f for z in r)]
        for z in [set(), set(), {rng.randrange(7)}, set(rng.sample(range(7), 2))]:
            es = {a for a in edges if not a & z}
            left, _ = run(v-z, es, f & es)
            assert left == set().union(*(r for r in stable
                                         if all(not w & z for w in r)))
            assert any(a <= w for a in f for w in left) == any(
                not w & z for w in records)
        count += 1
    print(count, "graphs, terminal families and common deletions checked")


def block(flexible):
    edges = set()
    for i in range(5):
        j = (i+1) % 5
        edges.update([e(10, i), e(11, 5+i), e(i, j), e(5+i, 5+j),
                      e(i, 5+i), e(j, 5+i)])
    a, b = 10, 0
    f = {e(a, b)}
    v = set(range(12))
    t = triangles(v, edges)
    assert len(t) == 20 and all(sum(w <= z for z in t) == 2 for w in edges)
    for i in v:
        row = {z-{i} for z in t if i in z}
        assert len(row) == 5 and not any(
            all(len(w & s) == 1 for w in row) for s in subsets(set().union(*row)))
    for i in v.copy()-({b} if flexible else {a, b}):
        edges.add(e(i, 12+i))
        v.add(12+i)
    assert rank(v, conflicts(v, edges)) == 12
    assert rank(v, conflicts(v, edges) | f) == 11+flexible
    for _ in range(6):
        left, out = run(v, edges, f)
        assert all(not e(a, b) <= w for w in left)
        assert rank(v, conflicts(v, out)) == 11+flexible
    print("block flexible =", flexible, "checked")


def labels(q):
    # One seed, two labels. All path and pendant edges are bare.
    v = set(range(5+4*q))
    edges = {e(1, 3), e(2, 4)}
    d = set()
    for i in (1, 2):
        for j in range(q):
            z = 5+2*((i-1)*q+j)
            d.add(z)
            edges.update([e(0, z), e(z, z+1), e(z+1, i), e(z, 3-i)])
    assert conflicts(v, edges) == edges
    for b in subsets({1, 2}):
        fixed = b | {0}
        free = v-fixed-set().union(*(a for a in edges if a & fixed))
        assert len(fixed)+rank(free, {a for a in edges if a <= free}) == (
            1+2*q+2-q*len(b))
    for fixed in subsets({0, 1, 2}):
        free = v-fixed-set().union(*(a for a in edges if a & fixed))
        best = len(fixed)+rank(free, {a for a in edges if a <= free})
        assert q*len(fixed)-(1+2*q+2-best) <= q
    v -= d | {0}
    out = {a for a in edges if a <= v}
    for i in (1, 2):
        row = [next(iter(w-{i})) for w in out if i in w]
        for j in range(q):
            v.add((i, j))
            out.update(e((i, j), u) for u in row)
    assert rank(v, conflicts(v, out)) == 2*q+2
    assert len(v) == 5+4*q-1


if __name__ == "__main__":
    small()
    block(False)
    block(True)
    for q in range(1, 5):
        labels(q)
    print("conditional credits and joint lift checked")
