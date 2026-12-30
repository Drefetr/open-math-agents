"""Finite controls for Batches.md. Run with assertions enabled."""
from itertools import combinations
from wing_rules import arcs


def subsets(xs):
    for i in range(len(xs) + 1):
        for t in combinations(xs, i):
            yield set(t)


def triangles(edges, vertices):
    return [list(combinations(t, 2)) for t in combinations(sorted(vertices), 3)
            if set(combinations(t, 2)) <= edges]


def graph(edges, vertices, first, second):
    assert first | second <= edges
    out = set()
    for tri in triangles(edges, vertices):
        a, b = [{i for i, e in enumerate(tri) if e in side}
                for side in (first, second)]
        assert 0 < len(a) < 3 and 0 < len(b) < 3
        out.update((tri[i], tri[j]) for i, j in arcs(a, b))
    return out


def inside(edges, x):
    return {e for e in edges if set(e).issubset(x)}


def closure(starts, steps):
    reached = starts.copy()
    while True:
        new = {b for a, b in steps if a in reached} - reached
        if not new:
            return reached
        reached.update(new)


def excursion():
    vertices = set(range(7))
    path = [(i, i+1) for i in range(6)]
    chords = [(i, i+2) for i in range(5)]
    first = set(path[::2] + chords[1::2])
    second = set(path[1::2] + chords[1::2])
    steps = graph(set(path + chords), vertices, first, second)
    assert steps == set(zip(path, path[1:]))
    x = {0, 1, 5, 6}
    assert not inside(first & second, x)
    assert inside(first ^ second, x) == {path[0], path[-1]}
    assert path[-1] in closure({path[0]}, steps)
    hybrids = [first ^ flip for flip in subsets(path)
               if all(a not in flip or b in flip for a, b in steps)]
    count = 0
    for x in subsets(vertices):
        ok = not inside(first & second, x) and not (
            closure(inside(first - second, x), steps) & inside(second - first, x))
        assert ok == any(not inside(h, x) for h in hybrids)
        count += 1
    print("excursion", len(steps), "steps,", len(hybrids), "hybrids,", count, "subsets")


def twins(k):
    x = set(range(4))
    v = 4
    batch = set(range(5, 5+k))
    d = x | batch
    host = d | {v}
    bases = {(0, 1), (2, 3)}
    first = {(a, z) for a in x for z in batch}
    edges = first | bases | {(a, v) for a in x}
    assert not any(len(inside(edges, t)) == 6 for t in combinations(host, 4))
    tris = triangles(edges, host)
    assert len(tris) == 2*(k+1) and set().union(*tris) == edges
    steps = graph(inside(edges, d), d, first, bases)
    assert closure(first, steps) & bases == bases
    assert all((f, b) in steps and (b, f) in steps
               for f in first for b in bases if f[0] in b)
    assert not any(tuple(sorted((z, w))) in bases and tuple(sorted((a, w))) in bases
               for a in x for z in batch | {v} for w in host)
    def safe(t):
        return not triangles(edges, t)
    if k == 1:
        assert [t for t in subsets(d) if len(t) >= 4 and safe(t)] == [x]
    cost = min(len(r) for r in subsets(x) if safe((x-r) | batch))
    assert cost == 2
    assert safe((x-{0, 2}) | batch | {v})
    cap = max(len(t) for t in subsets(host) if safe(t))
    assert cap == 3+k
    print("tips", k, "cost", cost, "safe maximum", cap)


if __name__ == "__main__":
    excursion()
    twins(1)
    twins(2)
