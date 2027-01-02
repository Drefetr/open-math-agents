"""Small intrinsic checks for the anchor construction. No Ramsey tables."""
from itertools import combinations
from random import Random
from repeated_opening import links, safe, rank
from exchange_circuits import subsets


def price(records):
    ground = set().union(*records)
    return min(len(X) for X in subsets(ground) if all(X & e for e in records))


def check(V, E, groups):
    old = links(E, V)
    r = rank(old, V)
    b = len(groups)
    # K2 with one anchor or a pentagon with anchors 0 and 2.
    Q = [(0, 1)] if b == 1 else [(i, (i+1) % 5) for i in range(5)]
    A = [0] if b == 1 else [0, 2]
    W = set(range(2 if b == 1 else 5))-set(A)
    q = {j: len(V)+j for j in W}
    P = set.union(*groups)
    z = {x: len(V)+5+x for x in P}
    N = {x: {u for u in V if frozenset((u, x)) in old} for x in P}
    out = list(E)+[(q[i], q[j]) for i, j in Q if i in W and j in W]
    rows = {}
    for a, group in zip(A, groups):
        for x in group:
            peers = group-{x}
            rows[x] = N[x]-set().union(*(N[y] for y in peers))
            template = {q[j] for j in W if (a, j) in Q or (j, a) in Q}
            out.extend((z[x], t) for t in rows[x] | peers | template)
    nodes = V | set(z.values()) | set(q.values())
    new = links(out, nodes)
    assert not any(e <= L for L in new.values() for e in new)
    assert all(bool(new[e]) == bool(old[e]) for e in old)
    assert sum(bool(L) for L in new.values())-sum(bool(L) for L in old.values()) == sum(
        len(set().union(*(e for e in old if e <= R))) for R in rows.values())
    best = 0
    for X in subsets(nodes):
        if not safe(X, new):
            continue
        best = max(best, len(X))
        T = X & V
        all_records = []
        h = 0
        seen = False
        for group in groups:
            sites = {x for x in group if z[x] in X}
            if len(sites) < 2:
                continue
            h += 1
            assert not T & group
            records = []
            for x in sites:
                B = [{u} for u in N[x] & T if not old[frozenset((x, u))]]
                B += [set(e) for e in old if e <= N[x] & T]
                assert all(D-rows[x] for D in B)
                records.extend(D | {x} for D in B)
            if price(records) > 1:
                assert any(price(list(L)) > 1 and len(set.union(*L) & group) == 2
                           and len(set.union(*L) & T) <= 4
                           for j in (2, 3) for L in combinations(records, j))
                seen = True
            all_records.extend(records)
        assert len(X) <= r+b+price(all_records)-h
        if len(X) > r+b:
            assert seen
    return best-r-b


if __name__ == "__main__":
    rng = Random(151)
    count = excess = 0
    V = set(range(7))
    for _ in range(45):
        E = [(i, j) for i, j in combinations(V, 2) if j >= 4 and rng.random() < .55]
        G = links(E, V)
        if any(e <= L for L in G.values() for e in G):
            continue
        for groups in [[set(range(4))], [{0, 1}, {2, 3}]]:
            excess += check(V, E, groups) > 0
            count += 1
    for p in (3, 4):
        V = set(range(2*p+1))
        E = [(i, j) for i, j in combinations(V, 2) if i//p != j//p]
        assert check(V, E, [set(range(p))]) == 0
    # x has ab,bc,cd and y has bc. Disjoint blockers require one owner.
    E = [(2, 3), (3, 4), (4, 5), (1, 3), (1, 4)]+[(0, j) for j in range(2, 6)]
    E.extend([(6, 2), (6, 5), (6, 7)])
    assert check(set(range(8)), E, [{0, 1, 6}]) == 1
    print(count, "installations,", excess, "excesses. Tripartite and path checks passed.")
