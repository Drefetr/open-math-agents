"""Finite checks for AdaptiveLayer.md. No dependencies outside this folder."""
from itertools import product, combinations
from random import Random
from record_splits import e, pairs, safe, subsets, conflicts, rank


def active(t, layer, edges):
    return {a for a in pairs(layer) if a in edges and
            any(all(e(i, x) in edges for i in a) for x in t)}


def alpha(s, f):
    return rank(s, {a for a in f if a <= s})


def verify(p, v, edges, rows, q, check_veto=True):
    original = conflicts(p | v, edges)
    assert safe(p, original)
    assert all(rows[i].isdisjoint(rows[j]) for i, j in q)
    base = {a for a in edges if a <= v} | {e(i, x) for i in p for x in rows[i]}
    old = conflicts(p | v, base)
    new = conflicts(p | v, base | q)
    assert new == old | q
    c = rank(p | v, original)
    count = 0
    for t in subsets(v):
        if not safe(t, old):
            continue
        assert safe(t, original)
        a = {i for i in p if safe(t | {i}, original)}
        j = {i for i in p if safe(t | {i}, old)}
        f = active(t, p, edges)
        assert j <= a and not any(b <= a and b & j for b in f)
        before = max(len(x) for x in subsets(p) if safe(t | x, original))
        after = max(len(x) for x in subsets(p) if safe(t | x, new))
        assert before - after == len(j) - alpha(j, q) + alpha(a-j, f)
        ell = c - len(t) - len(j)
        if check_veto:
            for d in subsets(p):
                r = max(len(x) for x in subsets(p-d) if safe(t | x, new))
                assert len(j)-r == len(j & d) + len(j-d) - alpha(j-d, q)
                assert alpha(a-j, f) <= ell
                assert len(p-a) >= len(p)-alpha(p, q)-(len(j)-r)-len(a-j)
            # Check (4) for all projected choices simultaneously by
            # minimizing the union of picks (a transversal on T).
            for x in subsets(p-a):
                bb = [w & t for w in original if len(w & x) == 1 and w <= t | x]
                cost = min(len(y) for y in subsets(t) if all(y & b for b in bb))
                assert alpha(x, f) <= ell + cost
        count += 1
    return count


def module():
    p, v = set('abcdkl'), set('AUBKWLyz')  # U=A prime, W=K prime
    rows = dict(a='AU', b='B', c='AUBy', d='AUBz', k='KW', l='L')
    rows = {i: set(s) for i, s in rows.items()}
    base = {e(i, x) for i in p for x in rows[i]} | {e(x, y) for x in 'KWL' for y in 'yz'}
    q = {e('a', 'b'), e('k', 'l')}
    g = base | {e('c', 'd')}
    verify(p, v, g, rows, q, False)
    result = []
    for graph in (g, base, g | q, base | q):
        bad = conflicts(p | v, graph)
        value = rank(p | v, bad)
        result.append(value)
        for r in (2, 4):
            # Direct class-count check: test every support and every
            # possible choice between a nonempty class and its leaves.
            nodes = p | {(x, i) for x in v for i in range(2*r-1)}
            twins = {x: {(x, i) for i in range(r)} for x in v}
            twins.update({i: {i} for i in p})
            edges = {e(a, b) for x, y in graph for a in twins[x] for b in twins[y]}
            edges.update(e(a, (x, j)) for x in v for a in twins[x] for j in range(r, 2*r-1))
            lifted = conflicts(nodes, edges)
            expected = {frozenset(choice) for w in bad
                        for choice in product(*(twins[i] for i in w))}
            expected.update(a for a in edges if any(isinstance(i, tuple) and i[1] >= r for i in a))
            assert lifted == expected
            assert max(len(s & p) + r*len(s & v) + (r-1)*len(v-s)
                       for s in subsets(p | v) if safe(s, bad)) == value + 8*(r-1)
    assert result == [7, 7, 7, 6]
    print("Original, sites alone, Q alone, both:", result, "and twin lifts passed")


if __name__ == '__main__':
    rng = Random(151)
    count = total = 0
    for _ in range(220):
        p, v = set(range(4)), set(range(4, 8))
        # Full neighbourhood rows, allowing triangles in the exterior.
        rows = {i: {x for x in v if rng.random() < .4} for i in p}
        ext = {a for a in pairs(v) if rng.random() < .28}
        edges = ext | {e(i, x) for i in p for x in rows[i]}
        for i, j in pairs(p):
            tips = rows[i] & rows[j]
            if not tips or any(a & tips and (a <= rows[i] or a <= rows[j]) for a in ext):
                continue
            if all(not {e(i, k), e(j, k)} <= edges for k in p-{i, j}):
                edges.add(e(i, j))
        if any(all(a in edges for a in pairs(z)) for z in combinations(p | v, 4)):
            continue
        q = {e(i, j) for i in (0, 1) for j in (2, 3) if not rows[i] & rows[j]}
        total += verify(p, v, edges, rows, q)
        count += 1
    print(count, "graphs and", total, "exterior selections passed")
    module()
