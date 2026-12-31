"""Direct checks for CommonRequests.md. Only local ranks, no Ramsey tables."""
from itertools import combinations
from random import Random
from cut_rewiring import conflicts, edge, powers, safe


def inside(g, w):
    return {e for e in g if e <= w}


def bare(v, g):
    return {e for e in conflicts(v, g) if len(e) == 2}


def has_k4(v, g):
    return any(len(inside(g, set(t))) == 6 for t in combinations(v, 4))


def check(v, g, groups, q):
    """Return None outside the hypotheses. Otherwise check each site selection."""
    sites = set(groups)
    old_bare = bare(v, g)
    rows, prices = {}, {}
    exact = True
    for i, a in groups.items():
        if inside(g, a):
            return
        r = {w for w in v if any(edge(x, w) in g for x in a)}
        rows[i] = r
        links = inside(g, r)
        if links & old_bare or any(len(inside(g, set(t))) == 3 for t in combinations(r, 3)):
            return
        used = set().union(*links)
        avoid = {w for w in r if any(edge(w, x) in old_bare for x in a)}
        if used & avoid:
            return
        prices[i] = used
        if r-used != avoid or any(not any(all(edge(x, w) in g for w in e) for x in a)
                                  for e in links):
            exact = False
    active = q - bare(sites, q)
    shared = {}
    for pair in q:
        i, j = pair
        common = rows[i] & rows[j]
        if inside(g, common):
            return
        for k in (i, j):
            if any(edge(w, x) in old_bare for w in common for x in groups[k]):
                return
            prices[k] |= common
        if common:
            active.add(pair)
        shared[pair] = common
    if has_k4(sites, q):
        return
    triangles = [t for t in conflicts(sites, q) if len(t) == 3]
    if any(set.intersection(*(rows[i] for i in t)) for t in triangles):
        return
    old = safe(v, g)
    bounds, corrected = {}, {}
    for chosen in powers(sites):
        if any(t <= chosen for t in triangles) or inside(q-active, chosen):
            continue
        anchors = frozenset().union(*(groups[i] for i in chosen))
        excluded = set().union(*(shared[e] for e in inside(q, chosen)))
        if anchors not in old or anchors & excluded:
            return
        for x, y in inside(g, anchors):
            if any(edge(x, w) in g and edge(y, w) in g for w in v-excluded):
                return
        bounds[chosen] = max(len(t) for t in old if anchors <= t and not t & excluded)
        edges = set().union(*(inside(g, rows[i]) for i in chosen))
        corrected[chosen] = max(
            len(t)
            for t in old if anchors <= t and not t & excluded and not inside(edges, t-anchors))
    graph = g | q | {edge(i, w) for i in sites for w in rows[i]}
    assert not has_k4(v | sites, graph)
    price = len(g-old_bare) + sum(map(len, prices.values())) + len(active)
    assert len(graph-bare(v | sites, graph)) == price
    actual = {}
    for t in safe(v | sites, graph):
        key = t & sites
        actual[key] = max(actual.get(key, 0), len(t & v))
    assert actual == corrected
    assert actual.keys() == bounds.keys()
    assert all(actual[i] <= bounds[i] for i in bounds)
    if exact:
        assert actual == bounds
    return exact, actual != bounds, any(shared.values()), max(len(i)+a for i, a in actual.items())


def main():
    rng = Random(151)
    v = set(range(6))
    count = [0]*5
    for _ in range(350):
        g = {edge(i, j) for i, j in combinations(v, 2) if rng.random() < .42}
        if has_k4(v, g):
            continue
        sites = [-1, -2, -3]
        roots = {i: rng.randrange(6) for i in sites}
        q = {edge(i, j) for i, j in combinations(sites, 2) if edge(roots[i], roots[j]) in g}
        clone = check(v, g, {i: {roots[i]} for i in sites}, q)
        assert clone and clone[0]
        assert clone[3] == max(len(t)+sum(w in t for w in roots.values()) for t in safe(v, g))
        count[0] += 1
        count[1] += clone[2]
        for i, j in combinations(v, 2):
            groups = {-1: {i, j}, -2: {rng.randrange(6)}}
            q = {edge(-1, -2)} if rng.randrange(2) else set()
            result = check(v, g, groups, q)
            if result:
                count[2] += 1
                count[3] += result[0]
                count[4] += result[1]
    # An extra marked edge between two different neighbourhoods has a third tip.
    # Private leaves make the two endpoints preferable to the other choices.
    v = set(range(10))
    g = {edge(x, y) for tri in [(0, 2, 3), (1, 4, 5), (2, 4, 6)]
         for x, y in combinations(tri, 2)}
    g |= {edge(3, 7), edge(5, 8), edge(6, 9)}
    strict = check(v, g, {-1: {0, 1}}, set())
    assert strict and not strict[0] and strict[1]
    count[2] += 1
    count[4] += 1
    print('clones, overlaps, grouped requests, exact cases, strict bounds:', count)
    assert all(count)
    # Two roots, shared loss one. A site edge lets both sites fit at the old cap.
    v = set(range(7))
    g = {edge(i//2, i+2) for i in range(4)} | {edge(6, i) for i in range(2, 6)}
    groups = {-1: {0}, -2: {1}}
    assert check(v, g, groups, {edge(-1, -2)})[3] == 4
    assert check(v, g, groups, set())[3] == 5


if __name__ == '__main__':
    main()
