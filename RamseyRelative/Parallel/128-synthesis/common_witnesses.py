"""Finite checks of the common-witness construction, with assertions enabled."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, powers, conflicts
from matched_contacts import nb


def double(g, labels):
    return {edge(i, j) for a, b in g
            for i in ([a, -a] if a in labels else [a])
            for j in ([b, -b] if b in labels else [b])}


def install(g, pairs, deleted):
    f = {e for e in g if not e & deleted}
    for a, b in pairs:
        if {-a, -b} & deleted:
            continue
        assert not nb(f, -a) & nb(f, -b)
        f.add(edge(-a, -b))
    return f


def control(r):
    pool = set(range(1, 2*r+1))
    w = 2*r+1
    aux = {w}
    g = {edge(x, w) for x in pool}
    for x in pool:
        y = x+1 if x % 2 else x-1
        g.add(edge(x, y))
        a = w+3*x-2
        b, c = a+1, a+2
        aux.update((a, b, c))
        g.update(edge(x, z) for z in (a, b, c))
        g.update(edge(i, j) for i, j in [(w, a), (a, b), (b, c), (c, y)])
    leaves = {v: v+6*r+1 for v in aux}
    g.update(edge(v, u) for v, u in leaves.items())
    start = max(leaves.values())+1
    left = list(range(start, start+4*r))
    right = set(range(start+4*r, start+5*r))
    g.update(edge(i, j) for i in left for j in right)
    g.update(edge(1+i//2, v) for i, v in enumerate(left))
    for e in g:
        a, b = e
        common = nb(g, a) & nb(g, b)
        assert all(not nb(g, v) & common for v in common)
        assert bool(common) == (e <= pool | aux)
    for x in pool:
        y = x+1 if x % 2 else x-1
        a = w+3*x-2
        cycle = [y, w, a, a+1, a+2]
        assert set(cycle) <= nb(g, x)
        assert all(edge(i, j) in g for i, j in zip(cycle, cycle[1:]+cycle[:1]))
    h = double(g, pool)
    pairs = [(2*i+1, 2*((i+1) % r)+2) for i in range(r)]
    assert all(nb(h, -a) & nb(h, -b) == {w} for a, b in pairs)
    f = install(h, pairs, {w})
    assert all(not nb(f, -a) & nb(f, -b) for a, b in pairs)
    cap = len(aux)+4*r
    best = 0
    for u in powers(pool):
        allowed = set(left) - set().union(*(nb(g, x) for x in u))
        old = len(aux)+len(u)+max(len(allowed), len(right))
        repeat = sum(bool({a, b} & u) for a, b in pairs)
        assert cap-old == min(len(u), 3*r-len(u))
        assert old+repeat <= cap
        best = max(best, old+len(u))
    assert best == cap+r


def sampled():
    rng = Random(151)
    v = set(range(1, 8))
    labels = {1, 2, 3, 4}
    count = 0
    for _ in range(60):
        g = set()
        for a, b in combinations(v, 2):
            common = nb(g, a) & nb(g, b)
            if rng.random() < .45 and not any(e <= common for e in g):
                g.add(edge(a, b))
        old = conflicts(v, g)
        h = double(g, labels)
        pairs = [(1, 2), (3, 4)]
        z = set().union(*(nb(h, -a) & nb(h, -b) for a, b in pairs))
        out = (v | {-i for i in labels}) - z
        f = install(h, pairs, z)
        bad = conflicts(out, f)
        for t in powers(out):
            if any(e <= t for e in bad):
                continue
            u = {abs(i) for i in t}
            assert not any(e <= u for e in old)
            assert len(t)-len(u) <= 2
            count += 1
    return count


if __name__ == "__main__":
    for size in (2, 3, 4, 6):
        control(size)
    print("Shared-tip controls passed. Safe selections checked", sampled())
