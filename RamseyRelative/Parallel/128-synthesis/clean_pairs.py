"""Local regressions for CleanPairs.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers


def project(pairs, bad):
    index = {x: i for i, pair in enumerate(pairs) for x in pair}
    assert len(index) == 2*len(pairs)
    projected = [frozenset(index[x] for x in t) for t in bad if t <= index.keys()]
    assert all(len(p) == len(t) for p, t in zip(
        projected, (t for t in bad if t <= index.keys())))
    # Uniform subsets have inclusion probability 2^-j for each j-set.
    assert sum(sum(e <= s for e in projected) for s in powers(range(len(pairs)))) == sum(
        2**(len(pairs)-len(e)) for e in projected)
    return set(projected)


def control(u, w):
    g, base, triangles = set(), set(), set()
    xs, ys, pairs = [], [], []
    for i in range(u):
        j, p = ('j', i), ('p', i)
        base.update([i, j])
        triangles.add(frozenset([i, j, p]))
        g.update([edge(i, j), edge(i, p), edge(j, p)])
        x = [('x', i, a) for a in range(w)]
        y = [('y', i, a) for a in range(w)]
        for z in x+y:
            leaf = ('l', z)
            base.add(leaf)
            g.update([edge(i, z), edge(z, leaf)])
        triangles.update(frozenset([i, a, b]) for a, b in product(x, y))
        if i:
            pairs.extend(zip(x, y))
        xs.extend(x)
        ys.extend(y)
    g.update(edge(x, y) for x, y in product(xs, ys))
    v = set().union(*g)
    bad = conflicts(v, g)
    assert triangles == {t for t in bad if len(t) == 3}
    assert not any(t <= base for t in bad)
    assert len(base) == 2*u*w+2*u
    for x, y in pairs:
        assert edge(x, ys[0]) in g and edge(y, ys[0]) not in g
        assert all(not {x, y} <= t or not t <= set(xs+ys) for t in bad)
    assert project(pairs, bad) == {edge(i, j) for i, j in combinations(
        range(len(pairs)), 2) if i//w != j//w}


def replay(n, hyper):
    active = set(range(n))
    log = []
    while active:
        i = min(active)
        active.remove(i)
        tails = [e-{i} for e in hyper if i in e and e-{i} <= active]
        cover = next(s for s in powers(active) if all(s & t for t in tails))
        log.append((i, cover))
    for owners in powers(range(3)):
        accepted, veto = set(), set()
        for i, cover in log:
            if i % 3 in owners and i not in veto and i % 3 not in {j % 3 for j in accepted}:
                accepted.add(i)
                veto.update(cover)
        assert not any(e <= accepted for e in hyper)
        if len(veto) < n//3:
            assert len(accepted) == len(owners)


if __name__ == '__main__':
    control(4, 3)
    control(5, 2)
    pairs = [(i, i+6) for i in range(6)]
    # A triangle on distinct pairs and a bare edge. Private tips outside the pool.
    graph = {edge(0, 1), edge(1, 2), edge(2, 0), edge(3, 4)}
    for i, j in pairs:
        graph.update((edge(i, j), edge(i, i+12), edge(j, i+12)))
    assert project(pairs, conflicts(range(18), graph)) == {frozenset([0, 1, 2]), edge(3, 4)}
    cases = [edge(0, 1), edge(1, 2), edge(2, 3), edge(4, 5),
             frozenset([0, 2, 4]), frozenset([1, 3, 5]), frozenset([2, 3, 4])]
    for hyper in powers(cases):
        replay(6, hyper)
    print("Clean pairs: two controls, mixed projection, 128 replay systems passed")
