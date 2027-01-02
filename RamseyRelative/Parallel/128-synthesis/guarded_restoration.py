"""Finite checks for GuardedRestoration.md."""
from itertools import combinations
from cut_rewiring import edge, powers, safe, rank
from forced_rows import inside
from private_cuts import graph


def local(pins):
    i, j, u, v, a, b, x, y, s, t, p, leaf = range(12)
    roots = {i, j}
    vertices = set(range(12)) - {a, b} | set([a, b][:pins])
    w = vertices-roots
    old = {edge(p, leaf)}
    for z, end in [(a, u), (b, v)][:pins]:
        old.update([edge(i, z), edge(z, end)])
    for triple in [(i, x, y), (j, u, v), (j, s, t), (p, x, y)]:
        old.update(edge(*pair) for pair in combinations(triple, 2))
    restored = old - {edge(i, x), edge(i, y)}
    start = restored - {edge(j, u), edge(j, v)}
    original = set(safe(vertices, old))
    cap = max(map(len, original))
    assert cap == rank(vertices, start) == 7
    assert rank(vertices, restored) == cap+1
    assert graph(vertices, restored)[2] & inside(restored, w) - graph(
        vertices, start)[2] == {edge(u, v)}

    def failures(f):
        choices = set(safe(vertices, f))
        for exterior in choices:
            if not exterior <= w:
                continue
            answers = {k for k in roots if exterior | {k} in original}
            if len(exterior)+len(answers) != cap:
                continue
            for k in roots-answers:
                if exterior | {k} in choices:
                    yield k, exterior, answers

    assert not list(failures(start))
    witnesses = list(failures(restored))
    assert witnesses and all(k == i and {u, v} <= ex for k, ex, _ in witnesses)
    row = graph(vertices, restored)[0][i]
    neighbours = graph(vertices, old)[0]
    allowed = [z for z in (u, v) if not row & neighbours[z]]
    if allowed:
        guard = allowed[0]
        result = restored | {edge(i, guard)}
        assert not list(failures(result))
        assert rank(vertices, result) == cap
        assert edge(i, guard) not in graph(vertices, result)[2]
        assert any(guard in ex for _, ex, _ in witnesses)
    else:
        assert pins == 2
        k, ex, answers = max(witnesses, key=lambda z: len(z[2]))
        assert ex == {u, v, x, y, s, t, leaf}
        assert not answers and ex in original
        assert {edge(i, a), edge(a, u), edge(u, v), edge(v, b), edge(b, i)} <= start
        assert not (neighbours[u] & neighbours[v] & w)
        for removed in powers(ex):
            if removed:
                assert int((ex-removed) | {j} in original) < len(removed)
        assert rank(vertices, restored | {edge(i, x)}) == cap
        assert not list(failures(restored | {edge(i, x)}))


def simultaneous():
    # One centre and an arbitrary star of newly supported edges.
    # Each changed user independently adds the centre or all free leaves.
    leaves = set(range(1, 5))
    star = {edge(0, x) for x in leaves}
    for pins in powers({0} | leaves):
        added = {0} if 0 not in pins else leaves-pins
        assert not inside(star, added)
        for selected in powers({0} | leaves):
            if inside(star, selected) and not selected & added:
                assert any(p <= pins for p in inside(star, selected))
    # Two different users may simultaneously choose opposite shores.
    users = {10, 11, 12}
    e = star | {edge(i, x) for i in users for x in ({0} if i == 10 else leaves)}
    assert not graph({0} | leaves | users, e)[2]


def groups(m, h, switched):
    assert 0 < switched < m and switched <= 2*h
    # Without a site an unchanged group can supply 2h, otherwise at
    # most h. Optimize over all selected counts paying the exact path bill.
    for occupied in range(min(h, switched)+1):
        values = {0: 0}
        for j in range(m):
            limit = h if occupied or j < switched else 2*h
            update = {}
            for count, score in values.items():
                for k in range(limit+1):
                    total = count+k
                    score2 = score+k-count*k
                    if total not in update or score2 > update[total]:
                        update[total] = score2
            values = update
        assert max(values.values())+occupied <= 2*h


if __name__ == '__main__':
    for count in range(3):
        local(count)
    simultaneous()
    for m, h in [(3, 1), (8, 2), (15, 3)]:
        for k in range(1, 2*h+1):
            groups(m, h, k)
    print("Three pin patterns, star guards and proper opening bills passed.")
