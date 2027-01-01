"""Finite regression checks for RequestDensity. Standard library only."""
from random import Random
from itertools import combinations
from record_splits import e, pairs, conflicts, safe, subsets

rng = Random(151)


def install(v, edges, labels, requests, graph, copies, exhaustive):
    f = conflicts(v, edges)
    ext = v-labels
    rows = [{x for x in ext if any(e(x, i) in edges for i in t)}
            for t in requests]
    charges = []
    for t, row in zip(requests, rows):
        bare = {x for x in row if any(e(x, i) in f for i in t)}
        bad = {a for a in f if a <= row}
        bad.update(a for a in edges if a <= row and a & bare)
        if exhaustive:
            charges.append(next(z for z in subsets(row) if all(z & a for a in bad)))
        else:
            assert all(len(a) == 2 for a in bad)
            charges.append({min(a) for a in bad})
    charges.extend(rows[i] & rows[j] for i, j in graph)
    z = set().union(*charges)
    sites = range(len(rows))
    for s in subsets(sites):
        if safe(s, graph):
            assert len(set().union(*(requests[i] for i in s))) >= len(s)
    vertices = ext-z
    output = {a for a in edges if a <= vertices}
    used = {}
    for a in range(copies):
        for i in sites:
            used[a, i] = requests[i]
            output.update(e((a, i), x) for x in rows[i]-z)
        output.update(e((a, i), (a, j)) for i, j in graph)
    g = conflicts(vertices | set(used), output)
    assert {a for a in f if a <= vertices} <= g
    if exhaustive:
        for s in subsets(vertices | set(used)):
            if safe(s, g):
                names = set().union(*(used[i] for i in s if i in used))
                assert safe((s & vertices) | names, f)
                assert len(s) <= len(s & vertices) + copies*len(names)
    else:
        assert output == g and f == edges
    return len(z), sum(map(len, charges))


def mixed():
    labels, v = set(range(3)), set(range(8))
    graph = {e(0, 1), e(1, 2)}
    req = [{0, 1}, {2}, {1}]
    count = 0
    for _ in range(240):
        edges = set()
        for a in pairs(v):
            if a <= labels or rng.random() > .45:
                continue
            x, y = a
            common = {z for z in v-a if e(z, x) in edges and e(z, y) in edges}
            if not any(b <= common for b in edges):
                edges.add(a)
        count += any(len(a) == 3 for a in conflicts(v, edges))
        install(v, edges, labels, req, graph, 2, True)
    assert count > 100
    print("Mixed decoder: 240 inputs,", count, "with triangles")


def lift():
    # Tests Hall inheritance and cost sharing, not asymptotic density.
    labels = set(range(12))
    req = [{x for x in labels if (x//2-i//2) % 6 in (0, 2)} for i in labels]
    graph = {e(i, j) for i, j in combinations(labels, 2)
             if (i//2-j//2) % 6 in (1, 5)}
    cheap = {e(x, y) for i, j in graph for x in req[i] for y in req[j]}
    assert conflicts(labels, cheap) == cheap
    v, edges = labels.copy(), set()

    def fresh():
        x = len(v)
        v.update((x, x+1))
        edges.add(e(x, x+1))
        return x

    for a in pairs(labels):
        i, j = a
        for _ in range(1 if a in cheap else 3):
            x = fresh()
            edges.update((e(i, x), e(j, x)))
        x, y = fresh(), fresh()
        edges.update((e(i, x), e(x, y), e(y, j)))
    for s in subsets(labels):
        if len(s) >= 4:
            assert 8*len(set(pairs(s))-cheap) >= len(s)**2
    bill, total = install(v, edges, labels, req, graph, 2, False)
    assert 0 < bill < total
    print("Lifted physical deletion and sum of local bills:", bill, total)


def pruning():
    # General integer version of the fingerprint step, with repeated draws.
    trials = 0
    for _ in range(200):
        pop = set(range(24))
        g = {a for a in pairs(pop) if rng.random() < .19}
        adj = {i: {j for j in pop-{i} if e(i, j) in g} for i in pop}
        sample = rng.choices(sorted(pop), k=80)
        s = set(range(48))
        degree = {i: sum(sample[j] in adj[sample[i]] for j in s) for i in s}
        cut, threshold = 12, 6
        discarded = {i for i in s if degree[i] > cut}
        assert cut*len(discarded) <= sum(degree.values())
        s -= discarded
        r, chosen = pop.copy(), []
        while True:
            i = next((i for i in s if len(adj[sample[i]] & r) >= threshold), None)
            if i is None:
                break
            chosen.append(i)
            r -= adj[sample[i]]
            before = len(s)
            s = {j for j in s if sample[j] in r}
            assert before-len(s) <= cut
        assert len(chosen)*threshold <= len(pop)
        assert r == pop-set().union(*(adj[sample[i]] for i in chosen))
        u = {x for x in r if len(adj[x] & r) < threshold}
        assert all(sample[i] in u for i in s)
        assert len(s) >= 48-len(discarded)-cut*len(chosen)
        trials += len(chosen) >= 2
    assert trials
    print("Pruning: 200 samples,", trials, "multi-step")


if __name__ == "__main__":
    mixed()
    lift()
    pruning()
