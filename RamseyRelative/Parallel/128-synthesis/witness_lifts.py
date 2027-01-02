"""Small direct checks for WitnessLifts.md, with ambient witnesses frozen."""
from itertools import combinations, product
import networkx as nx
from cut_rewiring import conflicts, edge, powers
from private_cuts import graph


def family(r, f):
    e, roots, s = set(), set(), set()
    for j in range(r):
        x, y, t, leaf, p = range(5*j, 5*j+5)
        e.update(edge(u, v) for u, v in combinations((x, y, t), 2))
        e.update([edge(t, leaf), edge(p, x), edge(p, y)])
        roots.add(p)
        s.update([x, y, leaf])
    for j in range(r-1):
        z = 5*r+j
        if j < f:
            roots.add(z)
            e.update([edge(z, 5*j), edge(z, 5*j+5)])
        else:
            e.update(edge(z, 5*k+3) for k in range(r))
    return set(range(6*r-1)), e, roots, s


def check(v, edges, roots, s, pivot, pair, listed):
    graph(v, edges)
    w = v-roots
    bad = conflicts(v, edges)
    induced = conflicts(w, {p for p in edges if p <= w})
    internal = {p for p in bad if p <= w}
    full = {i: {p-{i} for p in bad if i in p} for i in roots}
    thin = {i: {p for p in full[i] if len(p) == 1 or (i, p) in listed}
            for i in roots}

    def answer(lists, t):
        return {i for i in roots if not any(p <= t for p in lists[i])}

    cap = limit = 0
    for t in powers(w):
        if any(p <= t for p in internal):
            continue
        cap = max(cap, len(t)+len(answer(full, t)))
        if not any(p <= t for p in induced):
            limit = max(limit, len(t)+len(answer(thin, t)))
    assert cap == limit and not any(p <= s for p in induced)
    assert {p for p in thin[pivot] if p <= s} == {pair}
    a, responses = answer(full, s), answer(thin, s)
    assert len(s)+len(responses) == cap
    j = (responses-a) | {pivot}
    b = roots - a - j
    q = len(j)-1
    local = 0
    lift = False
    for t in powers(s):
        z = s-t
        available = answer(full, t)
        size = len(t)+len(available)
        local = max(local, size)
        if z:
            count = len(b & answer(thin, t))
            assert count < len(z)  # includes minimality off the pair
            assert cap-size >= len((a | j)-available)+len(z)-1-count
            if size == cap:
                assert a | j <= available and not pair <= t
                u = b & available
                assert len(u) == len(z)-1
                for sub in powers(u):
                    if sub:
                        assert len(set().union(*[p & z for i in sub
                                                 for p in thin[i] if p <= s])) > len(sub)
            lift |= j <= available and len(b & available) == len(z)-1
    gap = cap-local
    assert 0 <= gap <= q and (not gap) == (not q or lift)

    blockers = [(i, p) for i in roots for p in full[i] if p <= s]
    values = []
    for points in product(*(p for i, p in blockers)):
        h = nx.Graph()
        for (i, p), x in zip(blockers, points):
            h.add_edge(i, x)
        value = len(nx.max_weight_matching(h, maxcardinality=True))
        values.append(value)
        for k in j:
            for i, x in h.edges:
                h[i][x]['weight'] = int(i in b | {k} or x in b | {k})
            matching = nx.max_weight_matching(h, maxcardinality=True)
            assert len(matching) == value and b | {k} <= set().union(*matching)
    assert min(values) == len(b)+1+gap
    return cap, q, gap


def cone():
    # Optimize the disjoint path interiors and tip-leaf pairs exactly
    # for each fixed subset. Compare all 32 possible one-block lists.
    vertices = set(range(5))
    link = {edge(i, (i+1) % 5) for i in vertices}
    missing = {edge(*p) for p in combinations(vertices, 2)} - link
    a = len(link)+len(missing)+2
    maxima = {}
    for bonus in (False, True):
        values = {}
        for x in powers(vertices):
            used = {p for p in link if p <= x}
            path_total = sum(max(0, int(i not in x), int(j not in x))
                             for i, j in missing)
            tip_total = sum(max(int(not bonus), int(p not in used)) for p in link)
            values[x] = len(x)+path_total+tip_total
        maxima[bonus] = {listed: max(score+int(not any(p <= x for p in listed))
                                     for x, score in values.items())
                         for listed in powers(link)}
        assert max(values.values()) == a-int(bonus)
        assert all(score == a+int(not bonus and listed != link)
                   for listed, score in maxima[bonus].items())
    for left, right in product(powers(link), repeat=2):
        best = max(maxima[t][left]+maxima[t][right]+int(t) for t in maxima)
        assert (best <= 2*a+1) == (left == link or right == link)
    print("Pentagon block: both bonus states and all two-block list choices passed.")


if __name__ == '__main__':
    cone()
    for r in (1, 2, 3):
        for f in range(r):
            args = family(r, f)
            pair = edge(0, 1)
            result = check(*args, 4, pair, {(4, pair)})
            assert result == (4*r-1, r-1, r-1-f)
            print('r, f, (cap, deficit, gap):', r, f, result)
