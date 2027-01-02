"""Local checks for ErasureExposure. No Ramsey instance search."""
from itertools import combinations
from cut_rewiring import edge, conflicts, powers, safe


def neighbours(edges, v):
    return set().union(*(p for p in edges if v in p)) - {v}


def check_case(tips, damage, deleted, extra=()):
    # Fixed erasure edge 01. The witness omits only the exterior vertex 9.
    v = set(range(9)) | {9}
    e = edge(0, 1)
    w = v-{9}
    g = {e} | {edge(i, t) for i in e for t in tips}
    # Each spoke must remain supported after erasing 01.
    for index, (a, b) in enumerate(sorted(tuple(sorted(p)) for p in g-{e})):
        spare = 20+index
        v.add(spare)
        g.update((edge(a, spare), edge(b, spare)))
    for a, b in damage:
        g.update((edge(a, b), edge(a, 9), edge(b, 9)))
    g.update(edge(*p) for p in extra)
    assert all(not all(edge(*p) in g for p in combinations(four, 2))
               for four in combinations(v, 4))
    old = conflicts(v, g)
    assert not any(f <= w for f in conflicts(v, g-{e}))
    assert any(f <= w for f in old)
    assert all(e <= f for f in old if f <= w)
    h = v-deleted
    u = deleted | set().union(*(neighbours(g, x) for x in deleted))
    assert not e & u
    new = conflicts(h, {p for p in g if p <= h})
    lost = {p for p in new-old if len(p) == 2 and p <= w}
    assert all(p <= u for p in lost)
    cover = min((a for a in powers((w & u)-deleted)
                 if all(a & p for p in lost)), key=len)
    cost = len(w & deleted)+len(cover)
    reduced = w-deleted-cover
    for x in e:
        assert not any(f <= reduced-{x} for f in new)
    if cost >= 2 and len(deleted) == 1:
        assert not deleted & w
        assert any(a.isdisjoint(b) for a, b in combinations(lost, 2))
        for a, b in (tuple(p) for p in lost):
            assert neighbours(g, a) & neighbours(g, b) == deleted
    if cost == 1 and not any(f <= reduced for f in old):
        point, = w-reduced
        assert point in u and tips == {point}
        for base in powers(reduced):
            if e <= base:
                choices = {f-{point} for f in old if f <= base | {point}}
                assert choices == {e}
    return cost


def forest_and_entrants():
    # Surviving and non-surviving bases in a small host, including a
    # triangle with a tip outside the base.
    v = set(range(8))
    g = {edge(i, i+1) for i in range(7)} | {edge(0, 2), edge(3, 5)}
    h = v-{7}
    graph = {p for p in g if p <= h}
    choices = safe(h, graph)
    cap = max(map(len, choices))
    bases = [b for b in powers(v) if cap-1 <= len(b) <= cap]
    records = 0
    for b in bases:
        entrants = set().union(*(t-b for t in choices if len(b-t) <= 1))
        if b not in choices:
            continue
        payments = {x: next(b-t for t in choices if x in t and len(b-t) <= 1)
                    for x in entrants}
        for i in powers(entrants):
            if any(p <= i for p in graph):
                continue
            results = set()
            for part in powers(i):
                paid = set().union(*(payments[x] for x in part))
                result = (b-paid) | part
                assert result in choices and len(result) >= len(b)
                results.add(result)
            assert len(results) == 2**len(i)
            records += 1
    # Across any path, differences on its edges cover the end difference.
    path = [frozenset(range(i, i+4)) for i in range(12)]
    marked = set().union(*(a ^ b for a, b in zip(path, path[1:])))
    assert all(a ^ b <= marked for a, b in combinations(path, 2))
    return records


if __name__ == "__main__":
    assert check_case(set(), [], {9}) == 0
    assert check_case({2}, [], {6}) == 1
    assert check_case({2, 3}, [(4, 5), (4, 6)], {9}) == 1
    assert check_case({2}, [(2, 4), (2, 5)], {9}) == 1
    assert check_case({2, 3}, [(4, 5), (6, 7)], {9}) == 2
    assert check_case(set(), [(4, 5), (6, 7)], {9}) == 2
    print("Projection costs, last-tip encoding, disjoint sole tips and swap families:",
          forest_and_entrants())
