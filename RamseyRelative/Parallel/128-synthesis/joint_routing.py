"""Local checks for JointRouting.md. Run with assertions enabled."""
from itertools import combinations, product
from random import Random
from cut_rewiring import conflicts, edge, powers


def compose(a, b):
    return {(x, z) for x, y in a for t, z in b if y == t}


def check_installations():
    rng = Random(151)
    points = range(6)
    labels = range(5)
    pairs = list(combinations(points, 2))
    cases = set()
    for _ in range(3000):
        q = {(i, j) for i, j in combinations(labels, 2) if rng.randrange(4) == 0}
        q |= {(j, i) for i, j in q}
        lists = [set(rng.sample(labels, rng.randrange(4))) for x in points]
        b = set().union(*(set(product(row, repeat=2)) for row in lists))
        if b & q:
            continue
        h = {edge(x, y) for x, y in pairs if rng.randrange(5) == 0}
        required = {edge(x, y) for x, y in pairs if q.intersection(product(lists[x], lists[y]))}
        direct = all(not any(edge(x, z) in h | required and edge(y, z) in h | required
                             for z in points) for x, y in required)
        qb = compose(q, b)
        three = any(x == y for x, y in compose(compose(qb, qb), qb))
        qbq = compose(qb, q)
        two = any(qbq.intersection(product(lists[x], lists[y])) for x, y in h)
        one = any(edge(x, z) in h and edge(y, z) in h for x, y in required for z in points)
        cases.add((one, two, three))
        assert direct == (not (one or two or three))
    assert {(True, False, False), (False, True, False), (False, False, True),
            (False, False, False)} <= cases


def build(n, copies, twist):
    edges = {edge('u', 'v')}
    for c in range(copies):
        for i in range(n):
            x, y, tip = [(c, i, j) for j in range(3)]
            edges.add(edge(x, y))
            edges.update(edge(a, b) for a in (x, y) for b in (tip, 'uv'[i % 2]))
            for a in (0, 1):
                b = a ^ 1 ^ int(twist and i == 0)
                p = (c, i, 'p', a)
                edges.update([edge(p, (c, i, a)), edge(p, (c, (i+1) % n, b))])
    return set().union(*edges), edges


def pair_formula(vertices, edges):
    # Only incident labels need variables. Both pivots have surviving
    # obligations in the tested deletions, so use the full identity template.
    outside = vertices - {'u', 'v'}
    adj = {x: {y for y in outside if edge(x, y) in edges} for x in outside}
    labels = {}
    clauses = []
    for f in conflicts(vertices, edges):
        if len(f & {'u', 'v'}) != 1:
            continue
        x, y = f & outside
        label, = f - outside
        for z in (x, y):
            assert labels.setdefault(z, label) == label
        for tip in adj[x] & adj[y]:
            clauses.append((x, y, True, {x, y, tip}))
    for x, y in combinations(labels, 2):
        if labels[x] == labels[y]:
            if y in adj[x]:
                clauses.append((x, y, False, {x, y}))
        else:
            for tip in adj[x] & adj[y]:
                clauses.append((x, y, False, {x, y, tip}))
    return clauses


def feasible(clauses, deleted):
    reach = {}
    for x, y, val, tag in clauses:
        if tag & deleted:
            continue
        for a, b in ((x, y), (y, x)):
            reach.setdefault((a, not val), set()).add((b, val))
            reach.setdefault((a, val), set())
    for k in reach:
        for row in reach.values():
            if k in row:
                row.update(reach[k])
    return not any((x, not val) in row and (x, val) in reach[x, not val]
                   for (x, val), row in reach.items())


def check_cycles():
    for n, copies in [(4, 1), (6, 2), (10, 3)]:
        for twist in (False, True):
            vertices, edges = build(n, copies, twist)
            clauses = pair_formula(vertices, edges)
            assert feasible(clauses, set()) == (not twist)
            paid = {(c, 0, 2) for c in range(copies)}
            assert feasible(clauses, paid)
            if twist:
                assert all(not feasible(clauses, z) for z in powers(paid) if z != paid)
            # Directly install the all-zero choices on the remaining paths.
            outside = vertices - paid - {'u', 'v'}
            h = {e for e in edges if e <= outside}
            chosen = [{(c, i, 0) for c in range(copies)
                       for i in range(1, n) if i % 2 == bit} for bit in (0, 1)]
            required = {edge(x, y) for x, y in product(*chosen)}
            bare = {p for p in conflicts(outside, h | required) if len(p) == 2}
            assert required <= bare
            assert all(edge((c, 0, 0), (c, 0, 1)) in bare for c in range(copies))


if __name__ == '__main__':
    check_installations()
    check_cycles()
    print('Joint routing checks passed')
