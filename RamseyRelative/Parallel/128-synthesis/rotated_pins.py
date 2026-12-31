"""Controls for RotatedPins.md. Graph examples test local compatibility only."""
from itertools import combinations
from cut_rewiring import edge, conflicts, powers


def cone(base):
    # Centre, proposed pivot and two other tips, two leaves.
    i, v, t, u, w, z = range(base, base+6)
    side = {v, t, u}
    leaves = {w, z}
    g = {edge(i, x) for x in side | leaves}
    g.update(edge(x, y) for x in side for y in leaves)
    return g, (v, i, leaves, {t, u})


def check(cross):
    g, first = cone(0)
    h, second = cone(6)
    g.update(h | cross)
    seed = {12}
    p = seed | {0, 6}
    vertices = set(range(13))
    bad = conflicts(vertices, g)
    assert all(not all(edge(x, y) in g for x, y in combinations(four, 2))
               for four in combinations(vertices, 4))

    def safe(s):
        return all(not c <= s for c in bad)

    def available(s):
        assert safe(s)
        return {x for x in vertices-s if safe(s | {x})}

    w0, old = available(seed), available(p)
    assert old == vertices-p
    for v, i, leaves, tips in (first, second):
        for w in leaves:
            assert not any(edge(v, x) in g and edge(w, x) in g for x in old)
            assert edge(v, w) in conflicts(old, {e for e in g if e <= old})
    count = 0
    for j in powers({first[0], second[0]}):
        if not safe(seed | j):
            continue
        new = available(seed | j)
        assert len(new) >= len(w0)-6*len(j)
        selected = set()
        for v, i, leaves, tips in (first, second):
            if v not in j:
                continue
            for w in leaves:
                for t in tips:
                    if any(x == y or edge(x, y) in g
                           for x in j-{v} for y in {v, i, w, t}):
                        continue
                    assert {i, w, t} <= new and edge(v, t) not in g
                    assert {i, w, t} in bad and {i, w, v} in bad
                    assert {x for x in j if edge(w, x) in g} == {v}
                    for keep in powers(j):
                        assert new <= available(seed | keep)
                        assert safe(seed | keep | {i, w}) == (v not in keep)
                    selected.add((i, w))
                    count += 1
        if len(j) == 2 and not cross:
            assert len(selected) == 4
    return count


def sample_arithmetic():
    # Exact sum over a uniform two-point sample, with 4(D+1)
    # excluded partners per entry, including overlaps across entries.
    l, degree, d = 193, 5, 4
    total = 0
    for a, b in combinations(range(l), 2):
        counts = []
        for x, y in ((a, b), (b, a)):
            rows = [sum((y-x-i*d-j-1) % l >= 4*(degree+1)
                        for j in range(d)) for i in range(d)]
            value = sum(rows)
            if 4*value >= 3*d*d:
                assert 2*sum(2*r >= d for r in rows) >= d
            counts.append(value)
        if 8*sum(counts) >= 7*2*d*d:
            assert any(4*u >= 3*d*d for u in counts)
        total += sum(counts)
    assert 8*total >= 7*l*(l-1)*d*d


if __name__ == "__main__":
    assert check(set()) == 16
    assert check({edge(1, 10)}) == 14
    assert check({edge(1, 8)}) == 14
    sample_arithmetic()
    print("Inactive edges, simultaneous rotations, cross contacts and sample thresholds passed")
