"""Checks for DirectedRows.md with exact conditioning on sites."""
from itertools import combinations, permutations
from random import Random
from record_splits import e, rank, conflicts, pairs, safe, subsets


def prices(vertices, bad, sites, cap=None, expected=None):
    # Interpret all conflicts directly, split only independent components
    # of the remaining constraints after conditioning on selected sites.
    exterior = vertices-sites
    best = 0
    for chosen in subsets(sites):
        if not safe(chosen, bad):
            continue
        rest = {a-sites for a in bad if a & sites <= chosen}
        blocks = []
        for a in rest:
            big = set(a)
            for b in blocks[:]:
                if b & a:
                    big.update(b)
                    blocks.remove(b)
            blocks.append(big)
        val = len(chosen) + len(exterior) - sum(
            len(b)-rank(b, {r for r in rest if r <= b}) for b in blocks)
        best = max(best, val)
        if cap is not None and val > cap:
            assert val == cap+1 and chosen == expected
    return best


def exercise(t, rooted, mode, rng):
    p = set(range(t))
    bonus = t
    first = int(rooted)
    cycle = list(range(first, t))
    rng.shuffle(cycle)
    succ = dict(zip(cycle, cycle[1:]+cycle[:1]))
    directions = {(i, j) for i, j in succ.items()} if not rooted else set()
    for i, j in combinations(range(t), 2):
        if (i, j) not in directions and (j, i) not in directions:
            directions.add((i, j) if rng.randrange(2) else (j, i))
    exterior, old, bundle = set(), set(), {}
    nextid = t+1
    for i in p:
        for j in p-{i}:
            part = {nextid}
            nextid += 1
            if mode == "links" and rng.randrange(2):
                part.add(nextid)
                nextid += 1
                old.update(pairs(part))
            bundle[i, j] = part
            exterior.update(part)
            old.update(e(i, a) for a in part)
    for i, j in combinations(range(t), 2):
        old.add(e(min(bundle[i, j]), min(bundle[j, i])))
    n = {i: set().union(*(bundle[i, j] for j in p-{i})) for i in p}
    u = {i: set().union(*(bundle[i, j] for j in p-{i} if (i, j) in directions))
         for i in p}
    rows = {}
    if rooted:
        rows[bonus], rows[0] = n[0].copy(), n[0].copy()
        for i, j in directions:
            if 0 not in (i, j):
                rows[bonus].update(bundle[j, i])
                rows[0].update(bundle[i, j])
        for i in cycle:
            rows[i] = n[i] | bundle[succ[i], 0]
        expected = {0, bonus}
    else:
        rows[bonus] = set().union(*(n[i]-u[i] for i in p))
        for i in cycle:
            rows[i] = n[i] | u[succ[i]]
        expected = {bonus}
    if mode == "tight":
        for x in set().union(*(rows[i] for i in expected)):
            old.add(e(x, nextid))
            exterior.add(nextid)
            nextid += 1
    f = {a for a in old if a <= exterior}
    f.update(e(i, a) for i in rows for a in rows[i])
    closing = e(cycle[0], cycle[2])
    f.add(closing)
    before = conflicts(exterior | p, old)
    after = conflicts(exterior | set(rows), f)
    assert closing in after
    assert all(a in after for a in before if a <= exterior)
    c = prices(exterior | p, before, p)
    out = prices(exterior | set(rows), after, set(rows), c, expected)
    if mode == "paths":
        assert c == t*(t-1)//2 + 1 and out <= c
        if not rooted:
            assert out == c
    if mode == "tight":
        assert out == c+1
        base = exterior - set().union(*(rows[i] for i in expected))
        assert len(base | expected) == out and safe(base | expected, after)
        assert safe(base | (expected & p), before)
        if rooted:
            for s in subsets(p-{0}):
                swap = (base-set().union(*(bundle[i, 0] for i in s))) | s | {0}
                assert len(swap) == c and safe(swap, before)
    return out-c


def reuse():
    # Contacts on two independent shores, two points per neighbourhood.
    rng = Random(241)
    trials = 0
    for t in range(4, 8):
        for _ in range(8):
            edges = [(i, t+j) for i in range(t) for j in range(t)
                     if i != j and rng.random() < .38]
            d = {v: set() for v in range(2*t)}
            for v, w in edges:
                d[v].add(w % t)
                d[w].add(v % t)
            num = sum(len(d[v])*len(d[w])-len(d[v] & d[w])-1 for v, w in edges)
            total = 0
            size = 0
            for rest in permutations(range(1, t)):
                order = (0,) + rest
                pred = {j: order[i-1] for i, j in enumerate(order)}
                targets = {v for v in d if pred[v % t] in d[v]}
                total += sum(v in targets and w in targets for v, w in edges)
                size += 1
            assert total*(t-1)*(t-2) == num*size
            trials += 1
    print(trials, "contact reuse averages passed")


if __name__ == "__main__":
    reuse()
    rng = Random(151)
    for mode in ("paths", "links", "tight"):
        gains = [exercise(t, rooted, mode, rng)
                 for rooted in (False, True)
                 for t in range(4+int(rooted), 8) for _ in range(3)]
        print(mode, len(gains), "outputs,", gains.count(1), "excesses")
