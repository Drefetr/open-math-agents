"""Regression checks for SpokePeeling.md. The hub is the singleton shore."""
from itertools import combinations
from cut_rewiring import edge, powers, rank, conflicts


def vertices(pairs):
    return set().union(*pairs)


def peel(pairs, clashes):
    pairs = set(pairs)
    steps = []
    rounds = 0
    while pairs:
        p = vertices(pairs)
        deg = {x: sum(x in e and e <= p for e in clashes) for x in p}
        strip = [(e, x) for e in pairs for x in e if deg[x] == 1]
        if not strip:
            break
        rounds += 1
        for e, x in strip:
            if e in pairs:
                pairs.remove(e)
                steps.append((x, next(iter(e-{x}))))
    return pairs, steps, rounds


def control(n, t):
    # t=0 designates the rim path only. Otherwise use n pendant paths.
    base = {edge(i, (i+1) % n) for i in range(n)}
    designated = set()
    if not t:
        designated = base - {edge(0, n-1)}
    for j in range(2*t):
        layer = {edge(i+n*j, i+n*(j+1)) for i in range(n)}
        base.update(layer)
        if j % 2 == 0:
            designated.update(layer)
    hub = -1
    v0 = vertices(base)
    inside = base.copy()
    for tip, e in enumerate(designated, start=len(v0)):
        inside.update(edge(tip, x) for x in e)
    all_v = vertices(inside) | {hub}
    g = inside | {edge(hub, x) for x in v0}
    # Recover the eligible pairs from actual internal common neighbours.
    adj = {x: set() for x in all_v}
    for a, b in g:
        adj[a].add(b)
        adj[b].add(a)
    for a, b in g:
        assert not any(edge(x, y) in g for x, y in combinations(adj[a] & adj[b], 2))
    pairs = {e for e in inside if e <= adj[hub]
             and set.intersection(*(adj[x] for x in e)) - {hub}}
    assert pairs == designated and set(range(n)) <= vertices(pairs)
    for x in vertices(pairs):
        assert len(adj[x] & adj[hub]) >= 2
    core, steps, rounds = peel(pairs, base)
    assert rounds == t and core == (set() if t else pairs)
    chosen = set()
    if not t:
        # For any one omitted clash the other endpoints alternate.
        for i in range(n):
            row = {(i+k) % n for k in range(2, n, 2)}
            assert {e for e in base if e.isdisjoint(row)} == {edge(i, (i+1) % n)}
        chosen = set(range(1, n, 2))
    for x, y in reversed(steps):
        if y not in chosen:
            chosen.add(x)
    assert all(not e <= chosen for e in base)
    assert all(e & chosen for e in pairs)
    output = inside | {edge(hub, x) for x in chosen}
    after = conflicts(all_v, output)
    assert all(any(b <= a for b in after)
               for a in conflicts(all_v, g))
    if len(all_v) <= 12:
        assert rank(all_v, output) <= rank(all_v, g)
    print(n, "rim vertices,", rounds, "rounds,", len(core), "surviving pairs")


def menu_check():
    # A row can hit several menu pairs. Check every deletion of a sole
    # alternative in the odd cycle, then give that menu a second option.
    n = 7
    cycle = {edge(i, (i+1) % n) for i in range(n)}
    rows = [s for s in powers(range(n)) if not any(e <= s for e in cycle)]
    assert not any(all(e & s for e in cycle) for s in rows)
    for e in cycle:
        candidates = [s for s in rows if all(p & s for p in cycle-{e})]
        assert candidates and all(not e & s for s in candidates)
        for p in cycle-{e}:
            assert any((p | e) & s for s in candidates)


if __name__ == "__main__":
    menu_check()
    for size in (5, 9):
        for depth in (0, 1, 2, 5):
            control(size, depth)
