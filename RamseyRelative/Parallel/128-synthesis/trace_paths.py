"""Small physical and factored tests of TracePaths. Standard library only."""
from itertools import combinations, permutations
from random import Random
from candidate_reset import safe
from contact_tables import add, edge, rank, subs, triangle_free
from exterior_rows import conflicts
from heavy_wiring import graph
from matched_wiring import matching
from trace_anchors import install, sites


def rebuild(H, P, D, h, Y, targets):
    rows = [D]*(h-1)+[P | D]  # U empty in these tests
    near = {}
    for i, d in targets.items():
        Z = set().union(*(H[v] for v in H[i]))
        rows.append(H[i] | (P-{i}) | (D-Z))
        near[i] = {v for v in H[d] if H[v] & (H[i]-Y)}
    G = install(H, Y, rows)
    for i, d in targets.items():
        for x in H[d]-Y-near[i]:
            edge(G, i, x)
    return G, near


def inner(H, bans, D, T, d, near):
    missing = [d]+sorted(D-T-{d})
    choices = []
    for v in missing:
        blockers = [e-{v} for e in bans if v in e and e-{v} <= T]
        assert blockers
        if v == d:
            if any(not b & near for b in blockers):
                return None
            blockers = [b & near for b in blockers]
        choices.append({min(b) for b in blockers})
    for x in sorted(choices[0]):
        if matching([a-{x} for a in choices[1:]]) == len(choices)-1:
            assert x in near and x in T-D
            return x
    raise AssertionError("No inner matching")


def physical(rng):
    P, D = {3, 4}, {0, 1, 2}
    H = graph(10, [(3, 5), (4, 6), (0, 7), (0, 8), (0, 9)])
    for u, v in combinations(range(10), 2):
        if u in P or v in P or u == 0 or v in D or rng.random() > .43:
            continue
        common = H[u] & H[v]
        if all(not H[w] & common for w in common):
            edge(H, u, v)
    bans = conflicts(H)
    old = [s for s in subs(H) if safe(s, bans)]
    c = max(map(len, old))
    h = c-max(len(s) for s in old if not D & s)
    if h == 0:
        return []
    tops = [T for T in old if len(T) == c]
    results = []
    for Y in [set(), {5}, {8}]:
        G, near = rebuild(H, P, D, h, Y, {3: 0, 4: 0})
        f = conflicts(G)
        assert len(G) == len(H)+h+2-len(Y)
        assert all(len(e-set(H)) <= 1 for e in f)
        out = max(len(s)+sum(safe(s | {j}, f) for j in set(G)-set(H))
                  for s in subs(set(H)-Y) if safe(s, f))
        lists = []
        for i in sorted(P):
            Z = set().union(*(H[v] for v in H[i]))
            endpoints = set()
            for T in tops:
                if T & P != {i} or T & Y or not T & D <= Z:
                    continue
                x = inner(H, bans, D, T, 0, near[i])
                if x is not None:
                    endpoints.add(x)
            lists.append(endpoints)
        assert out <= c+any(lists)
        # Test the deletion used by the outer Hall proof for every sublist.
        for A in subs(P):
            if not A:
                continue
            X = set().union(*(lists[i-3] for i in A))
            for i in A:
                Z = set().union(*(H[v] for v in H[i]))
                after = {v for v in H[0]-X-Y if H[v] & (H[i]-Y-X)}
                for T in tops:
                    if T & P == {i} and not T & (X | Y) and T & D <= Z:
                        assert inner(H, bans, D, T, 0, after) is None
        assert matching(lists) == min(2-len(A)+len(set().union(
            *(lists[i-3] for i in A))) for A in subs(P))
        # No packets, full sites, trace budget or anchor. Use individual vetoes.
        veto = {i: {0} | {v for v in [1, 2] if not H[v] & H[i]} for i in P}
        only = install(H, Y, [H[i] | (P-{i}) | veto[i] for i in sorted(P)])
        for i in P:
            for x in H[0]-Y-near[i]:
                edge(only, i, x)
        rules = conflicts(only)
        assert all(len(e-set(H)) <= 1 for e in rules)
        for T in subs(set(H)-Y):
            if not safe(T, rules):
                continue
            live = {i for i in P if safe(T | {i+7}, rules)}
            if len(T)+len(live) > c:
                assert len(T) == c and T & P == live and len(live) == 1
                i = next(iter(live))
                assert not T & veto[i]
                assert inner(H, bans, veto[i], T, 0, near[i]) is not None
        results.append((out > c, matching(lists), any(0 in e and len(e) == 3 for e in bans)))
    return results


def separation():
    # Install the physical ContactTables graph after the path vertices.
    D, p = set(range(5)), 2
    H = graph(5, [])
    P = [add(H), add(H)]
    a = []
    for i, U in zip(P, [{1, 2}, {3, 4}]):
        a.append(add(H))
        for v in U | {i}:
            edge(H, v, a[-1])
    for _ in range(3):
        v = add(H)
        for j in [0]+a+[add(H)]:
            edge(H, v, j)
    x, y = add(H), add(H)
    edge(H, x, y)
    for v, i in zip((x, y), P):
        edge(H, v, i)
        edge(H, v, add(H))

    # Internal switch neighbours of 0 are remote. Represent the added
    # contacts at the switch by constructing the physical switch graph.
    from contact_tables import realize
    base, cap = realize({s: max(0, p-len(s)) for s in subs(D)}, D)
    offset = len(H)-len(D)
    for _ in range(len(base)-len(D)):
        add(H)
    for v in base:
        for w in base[v]:
            edge(H, v if v in D else v+offset, w if w in D else w+offset)
    c = cap+7
    G, near = rebuild(H, set(P), D, p, set(), {i: 0 for i in P})
    assert all(len(near[i]) == 3 for i in P)
    assert len(G) == len(H)+p+2
    assert triangle_free(G) and rank(G, set(G)) == c
    for order in permutations(P):
        old = install(H, set(), [D]+sites(H, D, order))
        assert rank(old, set(old)) == c+1
    print("Both orders failed, three paths per label, no-deletion gain 2")


if __name__ == "__main__":
    rng = Random(151)
    checks = [x for _ in range(60) for x in physical(rng)]
    print("Cases, excesses, positive matching, marked target:",
          len(checks), sum(e for e, m, t in checks), sum(m > 0 for e, m, t in checks),
          sum(t for e, m, t in checks))
    assert any(e for e, m, t in checks) and any(not m for e, m, t in checks)
    separation()
