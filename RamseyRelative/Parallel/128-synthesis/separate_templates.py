"""Small regressions for SeparateTemplates. Standard library, run with assertions."""
from random import Random
from seed_payment import conflicts, subsets
from return_slots import edge, independent


def hit(s, g):
    return any(a <= s for a in g)


def support(g):
    return frozenset().union(*g)


def allowed(groups, edges, bad):
    union = frozenset().union(*(support(g) for g in groups))
    singles = {next(iter(a)) for g in groups for a in g if len(a) == 1}
    return (sum(len(support(g)) for g in groups) == len(union)
            and independent(union, bad)
            and not any(e <= union and e & singles for e in edges))


def verify_output(v, edges, w, cap, groups, deleted, stats):
    old = {(x, i) for x in v - deleted for i in range(w[x])}
    out = set(old)
    graph = {edge(x, y) for x in old for y in old if edge(x[0], y[0]) in edges}
    bad = conflicts(v, edges)
    blocks = []
    for g in groups:
        g = {a for a in g if not a & deleted}
        for block in blocks:
            if len(block) < 2 and allowed(block + [g], edges, bad):
                block.append(g)
                break
        else:
            blocks.append([g])
    order = len(old)
    for j, block in enumerate(blocks):
        assert allowed(block, edges, bad)
        m = 2 if len(block) == 1 else 5
        order += m - len(block)
        template = {edge(i, (i+1) % m) for i in range(m)}
        labels = [0, 2][:len(block)]
        sites = {i: ("site", j, i) for i in range(m) if i not in labels}
        out.update(sites.values())
        graph.update(edge(sites[i], sites[y]) for i, y in template
                     if i in sites and y in sites)
        for label, g in zip(labels, block):
            graph.update(edge(sites[i], x) for i in sites for x in old
                         if edge(label, i) in template and x[0] in support(g))
    assert order == len(out)
    forbidden = conflicts(out, graph)
    assert all(len(s) <= cap or not independent(s, forbidden) for s in subsets(out))
    stats[0] += 1
    stats[1] += (len(blocks) > 1)
    stats[2] += sum(len(block) == 2 for block in blocks)
    stats[3] += (sum(len(support(g)) for g in groups)
                 > len(set().union(*(support(g) for g in groups))))


def saturate(rng, stats):
    v = frozenset(range(5))
    edges = {e for e in subsets(v) if len(e) == 2 and rng.random() < .42}
    if any(sum(e <= a for e in edges) == 6 for a in subsets(v) if len(a) == 4):
        return
    bad = conflicts(v, edges)
    safe = [s for s in subsets(v) if independent(s, bad)]
    w = {x: 1 + (rng.random() < .22) for x in v}

    def weight(s):
        return sum(w[x] for x in s)

    cap = max(map(weight, safe))
    d = {s: cap-weight(s) for s in safe}
    tests = list(edges) + [frozenset([x]) for x in v]
    menu = [g for g in subsets(tests) if allowed([g], edges, bad)]
    groups = []
    while True:
        tight = [s for s in safe if sum(not hit(s, g) for g in groups) == d[s]]
        pool = [g for g in menu if all(hit(s, g) for s in tight)]
        if not pool:
            break
        groups.append(rng.choice(pool))
        assert all(sum(not hit(s, g) for g in groups) <= d[s] for s in safe)
    for x in safe:
        if not independent(x, edges):
            continue
        a = min(d[s] for s in safe if x <= s)
        blockers = {f-x for f in bad if f & x}
        for g in menu:
            if not g <= blockers:
                continue
            s = next(s for s in tight if not hit(s, g))
            cost = min(weight(p) for p in subsets(s-x)
                       if all(t & p for t in blockers if t <= s))
            assert a <= d[s] + cost - weight(x-s)
            stats[4] += 1
    if groups:
        deleted = frozenset([rng.choice(sorted(v))])
        verify_output(v, edges, w, cap, groups, deleted, stats)


def tree(n, f):
    # Each index has one neutral leaf and n-1 ports, one per possible neighbour.
    edges, vertices, groups, paths, misses = set(), set(), [], [], []
    for i in range(n):
        x = [(i, j, 0) for j in range(2*n-1)]
        y = [(i, j, 1) for j in range(2*n-1)]
        vertices.update(x + y[1:])
        edges.update(edge(x[j], y[j]) for j in range(1, len(x)))
        for j in range(n-1):
            tri = [x[j], y[2*j+1], y[2*j+2]]
            edges.update(edge(tri[t], tri[t-1]) for t in range(3))
        groups.append({frozenset([v]) for v in x[n-1:]})
        misses.append(set(y[1:]))
        choices = []
        for j in range(n-1, len(x)):
            path = {j}
            while j:
                j = (j-1)//2
                path.add(j)
            choices.append({x[t] if t in path else y[t] for t in range(len(x))})
        paths.append(choices)
    for i, j in f:
        edges.add(edge((i, n-1+j, 0), (j, n-1+i, 0)))
    bad = conflicts(vertices, edges)
    assert sum(len(g) == 3 for g in bad) == n*(n-1)
    for indices in subsets(range(n)):
        assert allowed([groups[i] for i in indices], edges, bad) == independent(indices, f)
        s = set().union(*(misses[i] if i in indices else paths[i][i] for i in range(n)))
        assert independent(s, bad) and len(s) == n*(2*n-1)-len(indices)
        assert all(hit(s, groups[i]) == (i not in indices) for i in range(n))
    for i in range(n):
        for choice in paths[i]:
            s = choice.union(*(paths[j][j] for j in range(n) if j != i))
            assert independent(s, bad) and len(s & support(groups[i])) == 1


if __name__ == "__main__":
    rng = Random(151)
    stats = [0]*5
    for _ in range(130):
        saturate(rng, stats)
    assert min(stats) > 0
    print("outputs, multiple templates, pentagons, overlaps, joint tests:", *stats)
    for n in (3, 5, 9):
        tree(n, {e for e in subsets(range(n)) if len(e) == 2 and rng.random() < .6})
    print("tree conflict, miss patterns and private witnesses passed")
