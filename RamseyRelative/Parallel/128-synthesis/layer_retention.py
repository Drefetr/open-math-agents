"""Local finite checks of LayerRetention, standard library only."""
from itertools import combinations
from random import Random
from record_splits import e, pairs, safe, subsets, conflicts
from target_rows import run


def prepare(p, v, edges):
    ext = {a for a in edges if a <= v}
    near = {i: {x for x in v if e(i, x) in edges} for i in p}
    tips = {a: set.intersection(*(near[i] for i in a))
            for a in edges if a <= p}
    tips = {a: t for a, t in tips.items() if t}
    rows = {i: set().union(*(t for a, t in tips.items() if i in a)) for i in p}
    flags = {a for a in ext if any(a <= row for row in near.values())}
    tri, h = run(v, ext, flags)
    for a in flags:
        for t in tri:
            if a <= t:
                i = next(i for i in p if a <= near[i])
                return ({i} | a, t-a), None
    for i in p:
        for a in h:
            if a <= rows[i]:
                x, y = a
                assert any(i in b and x in tips[b] and i in c and
                           y in tips[c] and b != c for b in tips for c in tips)
                return ({i} | a, set()), (h, tips, rows)
    return None, (h, tips, rows)


def install(p, v, data, ret, old, exhaustive=True):
    h, tips, rows = data
    out = set(h)
    d = p-ret-set().union(*(a for a in tips if a & ret))
    for i in p-ret:
        assert all(a not in h for a in pairs(rows[i]))
        out.update(e(i, x) for x in rows[i])
    # New names are negative and all input points nonnegative.
    copy = {-1-i: i for i in d}
    out.update(e(j, i) for j, i in copy.items())
    out.update(e(-1-i, -1-j) for i, j in tips if {i, j} <= d)
    vertices = (p-ret) | v | set(copy)
    bad = conflicts(vertices, out)
    assert all(a in bad for a in out-h)
    assert len(vertices) == len(p)+len(v)-len(ret)+len(d)
    if exhaustive:
        for s in subsets(vertices):
            if safe(s, bad):
                back = ret | {copy.get(i, i) for i in s}
                assert len(back) == len(s)+len(ret) and safe(back, old)
    return vertices, out


def packing(s, v, edges, old, reserve):
    p = set(s)
    v = set(v)
    m = len(p)
    total = len(p | v)
    b = t = tested = 0
    while p:
        bare = next((a for a in old if len(a) == 2 and a & p and a & v), None)
        if bare:
            choice = (bare, set())
            b += 1
        else:
            choice, data = prepare(p, v, edges)
        if choice is None:
            for ret in subsets(p):
                if ret and safe(ret, data[1]):
                    install(p, v, data, ret, old)
                    tested += 1
            break
        a, extra = choice
        assert a in old and len(a & p) == 1 and a <= p | v
        assert extra <= v-a
        p -= a
        v -= a
        if reserve:
            v -= extra
            t += len(extra)
    count = m-len(p)
    # Check the book-keeping itself, without assuming first failure.
    assert total-len(p | v) == 3*count-b+t
    return tested


def module():
    p = set(range(5))
    v = set(range(5, 34))
    edges = {e(6, 7)}
    for i in range(4):
        edges.update([e(i, i+1), e(i, 5+i), e(i+1, 5+i)])
    for i in p:
        start = 9+5*i
        for j in range(5):
            edges.update([e(i, start+j), e(start+j, start+(j+1) % 5)])
    old = conflicts(v | p, edges)
    assert safe(p, old)
    choice, data = prepare(p, v, edges)
    assert choice == ({2, 6, 7}, set())
    vertices, out = install(p, v, data, {0, 2, 4}, old, False)
    assert len(vertices) == 31
    assert all(len(a) == 2 for a in conflicts(vertices, out))
    # Inspect all the path and tip choices. The five exterior rims
    # are independent-set factors, avoiding all their original triangles.
    for s in subsets(vertices & set(range(9))):
        if safe(s, out):
            assert safe(s | {0, 2, 4}, old)


if __name__ == "__main__":
    rng = Random(151)
    tested = cases = 0
    for _ in range(150):
        all_v = set(range(7))
        edges = {a for a in pairs(all_v) if rng.random() < .46}
        if any(all(a in edges for a in pairs(q)) for q in combinations(all_v, 4)):
            continue
        old = conflicts(all_v, edges)
        for s in rng.sample([a for a in subsets(all_v) if a and safe(a, old)], 4):
            original_v = all_v-s
            for reserve in (False, True):
                tested += packing(s, original_v, edges, old, reserve)
                cases += 1
    module()
    print(cases, "packing runs,", tested, "return choices and the path module passed")
