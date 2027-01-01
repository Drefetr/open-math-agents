"""Finite checks for JointChoices, without Ramsey tables."""
from itertools import combinations, product
from random import Random

from clearing_triples import edge
from selective_targets import data, safe, sides, subsets


def rule_checks(rng):
    count = passed = 0
    for _ in range(120):
        tickets = list(range(3))
        sites = list(range(6))
        pairs = {edge(2*i, 2*i+1) for i in tickets}
        cross = list(sides(sites)-pairs)
        allowed = {e for e in cross if rng.random() < .65}
        demands = []
        for _ in range(4):
            i, j = rng.sample(tickets, 2)
            x = {2*i+b for b in (0, 1) if rng.random() < .52}
            y = {2*j+b for b in (0, 1) if rng.random() < .52}
            demands.append((x, y))
        required = {edge(a, b) for x, y in demands for a in x for b in y}
        def legal(E):
            return all(not sides(t) <= E for t in combinations(sites, 3))
        predicted = (required <= allowed and legal(pairs | required)
                     and all(not x or not y or len(x) == len(y) == 1
                             for x, y in demands))
        actual = any(legal(pairs | A) and required <= A for A in subsets(allowed))
        assert predicted == actual
        count += 1
        passed += predicted
    assert 0 < passed < count
    print("Two-owner tests and successes:", count, passed)


def collective(rng):
    checked = residual = 0
    for _ in range(60):
        L, R = set(range(7)), set(range(7, 14))
        K = {edge(x, y) for x in L for y in R if rng.random() < .65}
        ref = {x: edge(x, (x+1) % 7) for x in L}
        ref.update({x: edge(x, x-1) for x in R if x > 7})
        K.update(ref.values())
        ref[7] = edge(7, 8)
        pair = {e: (2*i, 2*i+1) for i, e in enumerate(sorted(K, key=sorted))}
        F = set()
        for e, f in combinations(K, 2):
            if e & f:
                b = rng.randrange(2)
                F.add(edge(pair[e][b], pair[f][1-b]))
        exterior = F | {edge(*v) for v in pair.values()}
        rows = {}
        for i, e in ref.items():
            ends = set().union(*(set(pair[f]) for f in K if i in f))
            for b in (0, 1):
                x, y = pair[e][b], pair[e][1-b]
                rows[2*i+b] = {y} | {z for z in ends if edge(x, z) in F}
        Q = {edge(2*i, 2*i+1) for i in ref}
        for e in K:
            miss = [[2*i+b for b in (0, 1) if rows[2*i+b].isdisjoint(pair[e])]
                    for i in e]
            assert all(len(a) <= 1 for a in miss)
            for x, y in product(*miss):
                assert e & L and e & R
                Q.add(edge(x, y))
                residual += 1
        assert all(safe(row, exterior) for row in rows.values())
        assert all(not rows[x] & rows[y] for x, y in Q)
        assert not data(set(rows), Q)[0]
        checked += 1
    assert residual
    print("Collective choices, residual site edges:", checked, residual)


def control(m):
    core = set(range(m))
    D = {edge(i, (i+1) % m) for i in core}
    left = list(range(m+4))
    right = list(range(m+4, m+9))
    B = m+9
    labels = {i: m+i for i in range(B)}
    V = core | set(labels.values())
    E = D.copy()
    colour = [{} for _ in range(B)]
    rows = [set() for _ in range(2*B)]
    P, leaves = {}, set()

    def fresh():
        x = len(V)
        V.add(x)
        return x

    def leaf(x):
        y = fresh()
        leaves.add(y)
        E.add(edge(x, y))

    def tip(W):
        z = fresh()
        E.update(edge(z, x) for x in W)
        leaf(z)

    for x in core:
        N = {(x+1) % m, (x-1) % m}
        E.update(edge(labels[x], v) for v in N | {x})
        rows[2*x].add(x)
        rows[2*x+1].update(N)
        tip(N | {x})
    for i, j in product(left, right):
        k = j-m-4
        x, y = fresh(), fresh()
        e = edge(x, y)
        P[e] = edge(i, j)
        E.add(e)
        leaf(x)
        leaf(y)
        tip(e)
        for v, h in product(e, [i, j]):
            E.add(edge(v, labels[h]))
        z = [1, 1, 2, 4, 4][k]
        colour[i][x], colour[i][y] = z, (2*k+1-z) % 5
        rows[2*i+int(z != 2)].add(x)
        if i < m:
            for v in ({i} if z != 2 else {(i+1) % m, (i-1) % m}):
                E.add(edge(x, v))
        t = max(0, i-m+1)
        colour[j][x], colour[j][y] = t, (t+1) % 5
        w = [0, 2, 3, 3, 0][t]
        rows[2*j+int(w == 2)].add(x if t == w else y)
    for c in colour:
        E.update(edge(x, y) for x, y in combinations(c, 2)
                 if (c[x]-c[y]) % 5 in (1, 4))
    T, old = data(V, E)
    U = V-set(labels.values())
    exterior = {e for e in E if e <= U}
    tri, F = data(U, exterior)
    assert len(old) == len(leaves)
    targets = dict(P)
    targets.update({e: e for e in D})
    assert {e for e in exterior-F if any(e | {z} in T for z in labels.values())} == set(targets)
    for e, R in targets.items():
        assert {i for i, z in labels.items() if e | {z} in T} == set(R)
        for f in targets:
            if not f & e and targets[f] & R:
                assert not safe(e | f, F)
    for i in labels:
        incident = [e for e, R in P.items() if i in R]
        assert not any(safe(set(p), exterior) for p in product(*incident))
    assert all(safe(row, exterior) for row in rows)
    Q = {edge(2*i, 2*i+1) for i in labels}
    for e, R in targets.items():
        misses = [[2*i+b for b in (0, 1) if not rows[2*i+b] & e] for i in R]
        assert all(len(w) == int(e in P) for w in misses)
        for x, y in product(*misses):
            Q.add(edge(x, y))
    assert all(not rows[x] & rows[y] for x, y in Q)
    for e, R in targets.items():
        for choices in product(*[(2*i, 2*i+1) for i in R]):
            assert edge(*choices) in Q or any(rows[x] & e for x in choices)
    new = {s: len(V)+s for s in range(2*B)}
    out = exterior | {edge(new[x], new[y]) for x, y in Q}
    out |= {edge(new[x], v) for x in new for v in rows[x]}
    t, bare = data(U | set(new.values()), out)
    assert t == tri and bare == F | (out-exterior)
    assert safe(core | leaves, tri | F)
    assert safe(set(labels.values()) | leaves | set(range(0, m-1, 2)), T | old)
    for e in P:
        assert safe(e | {x for x in leaves if all(edge(x, y) not in F for y in e)}, tri | F)
    print("Core, obstructed tickets, new sites, joint conflicts:", m, B, len(new), len(Q)-B)


if __name__ == "__main__":
    rule_checks(Random(151))
    collective(Random(151))
    for m in (2, 5, 7):
        control(m)
