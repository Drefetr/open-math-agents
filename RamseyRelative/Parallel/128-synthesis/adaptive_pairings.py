"""Frozen conflict and intrinsic checks for AdaptivePairings (networkx)."""
from functools import lru_cache
from itertools import combinations, product
from random import Random

import networkx as nx

from shared_diamond_payments import forbidden, safe, sets


def matching(p, edges):
    g = nx.Graph()
    g.add_nodes_from(p)
    g.add_edges_from(edges)
    return len(nx.bipartite.maximum_matching(g, top_nodes=p)) // 2


def projection(t, p, j, fs):
    traces = [q-j for q in fs if q <= t | p | j]
    one = [q for q in traces if q <= p or q <= t]
    price = len(t)
    for d in sets(t | p):
        if not all(q & d for q in one):
            continue
        if any(not any(q & d == {x} for q in one) for x in d):
            continue
        lists = [list(product(q & t, q & p)) for q in traces if not q & d]
        for pairs in product(*lists):
            price = min(price, len(d) + matching(p-d, pairs) - len(p))
    direct = max(len(s) for s in sets(t | p) if safe(s | j, fs))
    assert direct == len(t)-price
    return price


def rectangle(t, p, family, fs, cap):
    pairs = {(x, y) for x in p for y in t
             if not any({x, y} <= s for s in family)}
    gap = len(p)-matching(p, pairs)
    size, x = max(((len(s)-len({b for a, b in pairs if a in s}), s)
                   for s in sets(p)), key=lambda q: q[0])
    assert gap == size
    z = t-{b for a, b in pairs if a in x}
    inside = [q for q in fs if q <= x | z]
    assert all(len(q) == 3 for q in inside)
    used = set()
    for q in inside:
        if not q & used:
            used.update(q)
    assert len(used) >= gap-(cap-len(t))
    return gap


def maxima(vertices, fs):
    # Branch on a vertex, memoizing the residual hypergraph.
    @lru_cache(None)
    def solve(v, f):
        if not f:
            return {v}
        singles = frozenset(x for q in f if len(q) == 1 for x in q)
        if singles:
            return solve(v-singles, frozenset(q for q in f if not q & singles))
        x = max(v, key=lambda a: sum(a in q for q in f))
        a = solve(v-{x}, frozenset(q for q in f if x not in q))
        b = solve(v-{x}, frozenset(q-{x} for q in f))
        answers = a | {s | {x} for s in b}
        m = max(map(len, answers))
        return {s for s in answers if len(s) == m}

    return solve(frozenset(vertices), frozenset(q for q in fs if q <= vertices))


def control():
    t, p, u, tips, edges = set(), set(), set(), set(), []
    for k, triple in enumerate(combinations('0123', 3)):
        tri = [a+str(k) for a in triple]
        edges.extend(combinations(tri, 2))
        for x in tri:
            (t if x[0] in '01' else p).add(x)
        if triple[:2] == ('0', '1'):
            tip = 'h'+str(k)
            tips.add(tip)
            for x in tri[:2] + [tip+'a', tip+'b']:
                t.add(x)
                edges.append((tip, x))
    copies = t | p
    for i in '0123':
        z, f, g = 'z'+i, 'f'+i, 'g'+i
        u.add(z)
        t.update([f, g+'a', g+'b'])
        p.add(g)
        edges.extend([(z, f), (z, g), (f, g), (g, g+'a'), (g, g+'b')])
        guards = {i+'a', i+'b'}
        (p if i in '01' else t).update(guards)
        edges.extend(product(guards | {z}, [x for x in copies if x[0] == i]))
    edges.extend([('z0', 'z1'), ('z2', 'z3')])
    v = t | p | u | tips
    assert (len(t), len(p), len(u), len(tips)) == (26, 14, 4, 2)
    fs = forbidden(v, edges)
    assert safe(t, fs) and safe(p, fs)
    assert t in maxima(v-p, forbidden(v-p, edges))
    opts = maxima(v, fs)
    requests = maxima(u, forbidden(u, edges))
    assert len(opts) == len(requests) == 4
    assert all(len(s) == 28 for s in opts)
    for j in requests:
        assert maxima(t | p | j, fs) == {s for s in opts if j <= s}
    gap = rectangle(t, p, opts, fs, 28)
    # The only mates with zero collision probability for P occurrences
    # are the two guards of their own group. Across copies use marginals.
    for x in p & copies:
        assert sum(x in s for s in opts) == 2
        for y in t:
            assert sum(y in s for s in opts) >= 2
            assert any({x, y} <= s for s in opts) == (y not in {x[0]+'a', x[0]+'b'})
    costs = nx.Graph()
    for x, y in product(p, t):
        weight = sum({x, y} <= s for s in opts)
        costs.add_edge(x, y, weight=4-weight)
    best = nx.max_weight_matching(costs, maxcardinality=True)
    assert len(best) == len(p)
    loss = sum(4-costs[x][y]['weight'] for x, y in best)/4
    assert loss >= 0.5
    tri = [q for q in fs if len(q) == 3 and q <= copies]
    assert len(tri) == 4 and len(set.union(*map(set, tri))) == 12
    flips = max(sum(len(s & q) == len(w & q) == 2 and
                    (s & q) != (w & q) and
                    all(q & v & p and q & v & t for v in (s, w))
                    for q in tri) for s, w in combinations(opts, 2))
    assert flips >= 8*loss**3/(81*len(p)**2)
    print('expected minimum collisions, simultaneous flips:', loss, flips)
    print('control: intrinsic rank 26, original rank 28, Hall gap', gap)


if __name__ == '__main__':
    rng = Random(151)
    t, p, j = set('abc'), set('xy'), set('uv')
    for _ in range(50):
        edges = [q for q in combinations('abcxyuv', 2) if rng.random() < .32
                 and not any(set(q) <= s for s in (t, p, j))]
        fs = forbidden(t | p | j, edges)
        for subset in sets(j):
            projection(t, p, subset, fs)
        opts = maxima(t | p | j, fs)
        rectangle(t, p, opts, fs, len(next(iter(opts))))
    control()
    print('Projection, rectangle, witness and uniqueness checks passed.')
