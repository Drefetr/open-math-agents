"""Finite checks for BranchReturns. No Ramsey number computation."""
from random import Random
from itertools import combinations
from record_splits import conflicts, e, pairs, safe, subsets
from routed_labels import verify

rng = Random(151)


def add(req, edges, rows, x, y):
    assert all(y not in d for d in req.values())
    users = {i for i, d in req.items() if x in d}
    assert all(not rows[y] & rows[z] for i in users for z in req[i])
    j = len(req)
    req[j] = {x, y}
    req[j+1] = {y}
    edges.update(e(i, j+1) for i in users)


def forests():
    tests = 0
    for n in range(2, 8):
        for _ in range(6):
            req, edges, rows = {0: {0}}, set(), {i: {i} for i in range(n)}
            k = set()
            for y in range(1, n):
                k.add(e(rng.randrange(y), y))
            # Allow all longer-range pairs to overlap, independently.
            for x, y in combinations(range(n), 2):
                if e(x, y) in k or any(x in a and y in b and a & b
                                       for a in k for b in k):
                    continue
                rows[x].add((x, y))
                rows[y].add((x, y))
            for y in range(1, n):
                parent, = [x for x in range(y) if e(x, y) in k]
                add(req, edges, rows, parent, y)
            tests += verify(req, edges, rows)
            # Equality forces equality on every induced subsystem.
            for u in subsets(set(range(n))):
                assert sum(d <= u for d in req.values()) == len(u)+sum(c <= u for c in k)
            # With a shared point at distance one or two, the forced
            # singleton/pair system contains a dependent independent set.
            for c in k:
                i, j = c
                bad = [{i}, {j}, {i, j}]
                assert len(bad) > len(set.union(*bad))
            for c, d in combinations(k, 2):
                if c & d:
                    i, j = c ^ d
                    bad = [{i}, {j}, set(c), set(d)]
                    assert len(bad) > len(set.union(*bad))
                    assert all(u & v or {i, j} <= u | v for u, v in combinations(bad, 2))
    return tests


def physical():
    # Pentagon at the core. Test witness multiplicity is small since only
    # the attained gain, not optimality against arbitrary deletions, is tested.
    h, m, b = 2, 4, 1
    t, d = h+2*m, b+m+1
    labels = set(range(t))
    k = {e(0, 1)}
    ends = set()
    for i in range(m):
        p = h+2*i
        ends.add(p+1)
        k.update([e(0, p), e(p, p+1)])
    rows = {x: set() for x in labels}
    base = set()
    def contact(xs):
        v = t+len(base)
        base.add(v)
        for x in xs:
            rows[x].add(v)
        return v
    z = {contact(labels) for _ in range(d)}
    for _ in range(3):
        contact(ends)
    for x in labels:
        contact({x})
    edges = set()
    for i, j in set(pairs(labels))-k:
        for _ in range(3):
            edges.add(e(contact({i}), contact({j})))
    g = edges | {e(i, v) for i in labels for v in rows[i]}
    leaves = {v: -1-v for v in base}
    g.update(e(v, w) for v, w in leaves.items())
    old = base | labels | set(leaves.values())
    assert conflicts(old, g) == g and safe(labels | set(leaves.values()), g)
    for i in labels:
        rows[i] -= z
    assert {e(i, j) for i, j in combinations(labels, 2)
            if safe(rows[i] | rows[j], edges)} == k
    req = {0: {0}, 1: {1}, 2: {0, 1}}
    adj = {e(0, 1)}
    for y in sorted(ends):
        add(req, adj, rows, 0, y-1)
        add(req, adj, rows, y-1, y)
    count = verify(req, adj, rows)
    exterior = old-labels-z
    site = {i: ('site', i) for i in req}
    new = exterior | set(site.values())
    out = {c for c in g if c <= exterior}
    out.update(e(site[i], site[j]) for i, j in adj)
    for i, ask in req.items():
        row = set().union(*(rows[x] for x in ask))
        assert safe(row, edges)
        out.update(e(site[i], v) for v in row)
    assert conflicts(new, out) == out
    assert len(new)-len(old) == m-1
    # All leaves, tree pair sites and a core maximum attain the upper bound from (1).
    selected = {site[0]} | {site[i] for i, ask in req.items() if len(ask) == 2}
    assert len(selected) == t and safe(selected | set(leaves.values()), out)
    return count, len(new)-len(old)


if __name__ == '__main__':
    print("forest selections:", forests())
    print("physical selections and gain:", physical())
