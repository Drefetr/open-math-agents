"""Checks for DiscordantReturns.md, with original conflicts frozen."""
from itertools import combinations, permutations
from cut_rewiring import conflicts, edge, matching, powers, rank


def forest(rows, links):
    w, b, chosen, fresh = set(), set(), [], set()
    r = max(len(y) for y, _ in rows)
    for i, (y, cover) in enumerate(rows):
        assert len(cover) == len(y)
        assert all(e & cover for t in y for e in links[t])
        shared, common = y & w, cover & b
        graph = {e for t in shared for e in links[t] if not e & common}
        step = matching(graph)
        assert len(step) >= len(shared)-len(common)
        for e in step:
            t = next(t for t in shared if e in links[t])
            old = next(c for owners, c in rows[:i] if t in owners)
            assert e & (old-cover) and e & (cover-old)
            a, = e-b
            assert a not in fresh
            fresh.add(a)
            chosen.append((t, e))
        w.update(y)
        b.update(cover)
    assert len(chosen) >= len(b)-len(w)
    assert all(sum(t == y for t, _ in chosen) <= r*r for y in w)
    # Direct cycle check by merging components.
    comp = {a: {a} for a in b}
    for _, (a, c) in chosen:
        assert c not in comp[a]
        merged = comp[a] | comp[c]
        for v in merged:
            comp[v] = merged
    return len(chosen)


def overlap():
    links = {i: {edge(2*i, 2*i+1)} for i in range(4)}
    rows = [({0, 1}, {0, 2}), ({1, 2}, {3, 4}), ({0, 2}, {1, 5}),
            ({2, 3}, {4, 6}), ({0, 3}, {0, 7})]
    for order in permutations(rows):
        assert forest(order, links) == 4
    # One owner with two alternatives covering a star via its centre
    # or both leaves, and another requiring one leaf.
    links = {0: {edge(0, 1), edge(0, 2)}, 1: {edge(1, 3)}}
    for order in permutations([({0, 1}, {0, 1}), ({0, 1}, {1, 2})]):
        assert forest(order, links) == 1


def two_candidates():
    # Only simultaneous presence activates the triangle on the first owner.
    # Test the record rule alone, without assuming residual optimality.
    base, w, z = set(range(6)), {6, 7, 8}, {9, 10}
    links = {i+6: {edge(2*i, 2*i+1)} for i in range(3)}
    g = {edge(6, 9), edge(6, 10), edge(9, 10)}
    for i, owner in enumerate(sorted(w)):
        g.update(links[owner])
        g.update(edge(owner, p) for p in (2*i, 2*i+1))
    g.update(edge(x, p) for x, pair in [(9, (2, 3)), (10, (4, 5))] for p in pair)
    bad = conflicts(base | w | z, g)
    assert {e for e in bad if e <= w | z} == {frozenset({6, 9, 10})}
    assert all(len(e & base) == 2 for e in bad if e & base)
    assert forest([({6}, {0}), ({7}, {2}), ({8}, {4})], links) == 0
    assert not any(e <= (w-{6}) | z for e in bad)


def control(q):
    g, rows, links = set(), [], {}
    z, w, base = set(), set(), set()
    for i in range(q):
        u, a, b, v, y, x = range(6*i, 6*i+6)
        part = {u, a, b, v}
        local = {edge(u, a), edge(a, b), edge(b, v), edge(y, a), edge(y, b)}
        local.update(edge(x, p) for p in part)
        assert rank(part | {x, y}, local) == 4
        assert not any(all(edge(*p) in local for p in combinations(k, 2))
                       for k in combinations(part | {x, y}, 4))
        base.update(part)
        z.add(x)
        w.add(y)
        g.update(local)
        links[y] = {edge(a, b)}
        rows.extend([({y}, {a}), ({y}, {b})])
    bad = conflicts(z | w | base, g)
    assert all(len(e & base) == 2 and len(e) == 3 for e in bad)
    assert forest(rows, links) == forest(rows[::-1], links) == q
    image = set().union(*(b for _, b in rows))
    assert all(e & image for e in bad)
    assert len(image)-len(w) == len(z)
    for veto in powers(w):
        used = set(veto)
        m = 0
        for y in sorted(w):
            for point in next(iter(links[y])):
                record = {y, y+1, point}
                if not used & record:
                    used.update(record)
                    m += 1
        assert m == q-len(veto)
        assert len(z)/2 <= 2*(len(veto)+2*m)+2*m


if __name__ == "__main__":
    overlap()
    two_candidates()
    for copies in (1, 3, 7):
        control(copies)
    print("Discordant returns: overlap orders, forests and exact-cap copies passed")
