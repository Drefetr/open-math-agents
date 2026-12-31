"""Direct checks for ExchangeFamilies.md. All graph witnesses are recomputed."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def verify(v, e, base, labels):
    choices = safe(v, e)
    cap = max(map(len, choices))
    bad = conflicts(v, e)
    assert base in choices and not any(base < s for s in choices)
    assert not any(z <= labels for z in e)
    contacts = {i: frozenset(t for t in base if edge(i, t) in e) for i in labels}
    assert not any(contacts[i] & contacts[j] for i, j in combinations(labels, 2))
    outside = v-base-labels
    masks = powers(base)
    def optimal(insert):
        feasible = [d for d in masks if (base-d) | insert in choices]
        return [d for d in feasible if len(d) == len(feasible[0])]
    single = {i: optimal({i})[0] for i in labels}
    def cost(a):
        return sum(len(single[i]) for i in a)
    rows = {}
    for a in powers(labels):
        dropped = frozenset().union(*(single[i] for i in a))
        seed = (base-dropped) | a
        assert seed in choices
        assert all(s & (labels | base) == seed for s in choices if seed <= s)
        rows[a] = seed
    for a in rows:
        for b in rows:
            assert len(base & (rows[a] ^ rows[b])) == cost(a ^ b)
    opt = {(a, z): optimal(a | z) for a in rows for z in powers(outside)
           if a | z in choices}
    q = {key: len(ds[0]) for key, ds in opt.items()}
    score = {(a, z): len(z)+cost(a)-q[a, z]+len(base)-cap for a, z in q}
    positive = [(a, z) for (a, z), f in score.items() if f > 0]
    minimal = [(a, z) for a, z in positive if not any(
        b <= a and w <= z and (b, w) != (a, z) for b, w in positive)]
    for a, z in minimal:
        assert a and z and score[a, z] == 1
        assert all(q[a, z-{y}] == q[a, z] for y in z)
        for b in powers(a)[1:]:
            assert q[a, z]-q[a-b, z] <= cost(b)-1
        for d in opt[a, z]:
            for i in a:
                r = d & contacts[i]
                assert any(t <= base | (a-{i}) | z and t & z and
                           t & d and (t & d) <= r for t in bad)
    points = {(i, j) for i in v for j in range(len(single[i]) if i in labels else 1)}
    edges = {edge(x, y) for x, y in combinations(points, 2) if edge(x[0], y[0]) in e}
    assert max(map(len, safe(points, edges))) == cap+max(score.values())
    for paid in powers(outside):
        if all(paid & z for a, z in minimal):
            rem = {x for x in points if x[0] not in paid}
            assert max(map(len, safe(rem, {p for p in edges if p <= rem}))) <= cap
    return len(rows), len(minimal), sum(len(a) > 1 for a, z in minimal)


if __name__ == "__main__":
    totals = [0, 0, 0]
    # Two disjoint top contacts per label, with optional triangle support.
    for left, right in [(False, False), (True, False), (True, True)]:
        fixed = {edge(t, 4+t//2) for t in range(4)}
        if left:
            fixed.add(edge(0, 1))
        if right:
            fixed.add(edge(2, 3))
        for row in powers(range(4))[1:]:
            e = fixed | {edge(6, t) for t in row}
            v = frozenset(range(7))
            if frozenset(range(4)) | {6} in safe(v, e):
                continue
            result = verify(v, e, frozenset(range(4)), frozenset((4, 5)))
            totals = [x+y for x, y in zip(totals, result)]
    for m in range(2, 6):
        edges = {edge(t, m) for t in range(m)} | {edge(0, m+1)}
        assert verify(frozenset(range(m+2)), edges, frozenset(range(m)),
                      frozenset([m])) == (2, 1, 0)
    assert min(totals) > 0
    print("Exchange states, minimal pairs, multi-label pairs:", totals, "and four stars")
