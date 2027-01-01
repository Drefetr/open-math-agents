"""Direct witness, distance, and local rank checks for ExteriorGuards.md."""
from random import Random
from record_splits import conflicts, e, rank, safe, pairs, subsets


def family(t):
    p = set(range(t))
    q = {(i, j): t+i*t+j for i in p for j in p-{i}}
    n = {i: {q[i, j] for j in p-{i}} for i in p}
    g = {e(i, v) for i in p for v in n[i]} | {e(q[i, j], q[j, i]) for i, j in pairs(p)}
    switches = {i: set() for i in p}
    edges = []
    cur = t+t*t

    def tree(i, leaves):
        nonlocal cur
        if len(leaves) == 1:
            return
        a, b = cur, cur+1
        cur += 2
        switches[i].update([a, b])
        edges.append((a, b))
        g.add(e(a, b))
        mid = len(leaves)//2
        for x, half in [(a, leaves[:mid]), (b, leaves[mid:])]:
            g.update(e(x, y) for y in half)
            tree(i, half)

    for i in p:
        tree(i, sorted(n[i]))
    groups = {i: switches[i] | n[i] for i in p}
    v = set().union(*groups.values())
    # Cover nonedges by extending the paper's rows.
    hubs, covered = set(), set()
    for pair in pairs(sorted(v)):
        if pair in g or pair in covered:
            continue
        row = set(pair)
        for i in p:
            if not (row & groups[i]):
                row.add(min(switches[i]))
        for x in sorted(v-row):
            if all(e(x, y) not in g for y in row):
                row.add(x)
        covered.update(pairs(row))
        hubs.add(cur)
        g.update(e(cur, x) for x in row)
        cur += 1
    bank = set(range(cur, cur+len(hubs)+1))
    g.update(e(a, b) for a in bank for b in hubs)
    allv = p | v | hubs | bank
    assert conflicts(allv, g) == g
    adj = {x: set() for x in allv}
    for a, b in g:
        adj[a].add(b)
        adj[b].add(a)
    diameter = 0
    for x in allv:
        seen = {x}
        for dist in range(1, 4):
            seen.update(set().union(*(adj[y] for y in seen)))
            if seen == allv:
                diameter = max(diameter, dist)
                break
        assert seen == allv
    assert diameter == 3
    for i in p:
        local = groups[i] | {i}
        assert rank(local, {a for a in g if a <= local}) == t-1
        for s in subsets(n[i]):
            lost = sum(bool(adj[a] & s) and bool(adj[b] & s) for a, b in edges)
            assert lost == max(0, len(s)-1)
    cap = len(bank)+len(edges)+t
    assert cap == len(bank)+t*(t-1)

    def extend(chosen):
        result = set(chosen) | bank
        for a, b in edges:
            x = b if adj[a] & chosen else a
            assert not adj[x] & chosen
            result.add(x)
        return result

    # Check the escape. For the no-hub branch, drop all cross-group
    # edges except those in the two affected groups to bound rank.
    r, j, k = 0, 1, 2
    x = adj[q[j, k]] - {j} - hubs
    assert not x & (n[r] | n[j]) and not any(adj[a] & n[r] for a in x)
    z = max(allv)+1
    out = g | {e(r, j)} | {e(r, a) for a in x}
    out.update(e(z, a) for a in (n[r] | n[j])-{q[j, r]})
    assert conflicts(allv | {z}, out) == out
    local = set().union(*(groups[i] | {i} for i in (r, j, k))) | {z}
    # Instead of a large search, condition on r,j,z and all contacts
    # at j, leaving only independent groups with some forbidden vertices.
    fixed = {r, j, z} | n[j]
    inner = {a for a in out if a <= local}
    bound = 0
    for s in subsets(fixed):
        if not safe(s, inner):
            continue
        exclude = set().union(*(a-s for a in inner if a & s))
        value = len(s)
        for i in (r, j, k):
            part = ((groups[i] | {i}) & local) - fixed - exclude
            value += rank(part, {a for a in inner if a <= part})
        bound = max(bound, value)
    assert bound <= 3*(t-1)
    example = extend({q[i, (i+1) % t] for i in p})
    assert len(example) == cap and safe(example, out)
    print(t, "pivots,", len(hubs), "hubs, diameter", diameter, "cap", cap)

    rng = Random(151)
    sites = list(range(z+1, z+t+2))
    # Every new triangle lies entirely on contacts and sites.
    contacts = set(q.values())
    base = {a for a in g if a <= contacts}
    other = {a for a in g if not (a & p)} - base
    triangles = singles = doubles = 0
    for trial in range(24):
        f = base.copy()
        for idx, site in enumerate(sites):
            label = idx % t
            for a in q.values():
                if (a in n[label] if trial % 3 == 0 else rng.random() < .35):
                    f.add(e(site, a))
        for a, b in pairs(sites):
            if rng.random() < .25 and not any(
                    all(link in f for link in [e(a, x), e(b, x), e(a, y), e(b, y)])
                    for x, y in list(f) if not {x, y} & {a, b}):
                f.add(e(a, b))
        # Filter additions against old contacts and earlier site edges.
        bad = conflicts(contacts | set(sites), f)
        triangles += any(len(a) == 3 for a in bad)
        assigned = {}
        for site in sites:
            reach = {i: {i} | {l for l in p-{i} if e(site, q[i, l]) not in bad} for i in p}
            arcs = {i: reach[i]-{i} for i in p}
            for a in p:
                for i in p:
                    if a in reach[i]:
                        reach[i] |= reach[a]
            sink = min(reach.values(), key=len)
            if len(sink) >= 3:
                cycle = next((i, l, m) for i in sink for l in arcs[i] for m in arcs[l]
                             if i in arcs[m])
                succ = dict(zip(cycle, cycle[1:]+cycle[:1]))
                while len(succ) < t:
                    i = next(i for i in p-succ.keys() if arcs[i] & succ.keys())
                    succ[i] = min(arcs[i] & succ.keys())
                witness = extend({q[i, l] for i, l in succ.items()}) | {site}
                singles += 1
                break
            i = min(sink)
            if i in assigned:
                witness = extend({q[l, i] for l in p-{i}}) | {site, assigned[i]}
                doubles += 1
                break
            assigned[i] = site
        assert len(witness) == cap+1 and safe(witness, bad) and safe(witness, other)
    assert triangles and singles and doubles
    print(triangles, "with triangles,", singles, "single and", doubles, "double witnesses")


if __name__ == "__main__":
    for size in (4, 5, 6):
        family(size)
