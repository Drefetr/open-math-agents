"""Support-sensitive checks for SwitchCuts. Requires NetworkX."""
from itertools import combinations, product
from random import Random
import networkx as nx
from shared_diamond_payments import forbidden, sets, safe


def flow(t, p, j, pairs):
    g = nx.DiGraph()
    m = len(t)
    source, sink = 's', 'd'

    def arc(u, v):
        g.add_edge(u, v, capacity=m+2*len(j)+1)

    g.add_nodes_from([source, sink])
    for i in list(t) + [('in', z) for z in j] + [('out', z) for z in j]:
        g.add_edge((i, 0), (i, 1), capacity=1)
    for z in j:
        arc(source, (('in', z), 0))
        arc((('out', z), 1), sink)
    for i in t - set(p.values()):
        arc((i, 1), sink)
    for a, b in pairs:
        if b in j or a in t:
            a, b = b, a
        if a in j:
            if b in t:
                arc((('in', a), 1), (b, 0))
            else:
                arc((p[b], 1), (('out', a), 0))
        else:
            assert a in p and b in t
            arc((p[a], 1), (b, 0))
    val, (left, _) = nx.minimum_cut(g, source, sink)
    # Reconstruct the reachable part of the split network after cutting.
    cut = {a[0] for a, b in g.edges if a in left and b not in left}
    assert len(cut) == val
    g.remove_nodes_from([(i, k) for i in cut for k in (0, 1)])
    live = nx.descendants(g, source)
    assert sink not in live
    inv = {i: x for x, i in p.items()}
    r = {inv[i] if (i, 1) in live else i for i in t-cut}
    r.update(z for z in j if ('in', z) not in cut and ('out', z) not in cut)
    assert len(r) >= m+len(j)-val
    assert all(not {a, b} <= r for a, b in pairs)
    return val, r


def compare(t, p, j, fs):
    universe = t | set(p) | j
    best = max(len(r) for r in sets(universe) if safe(r, fs)
               and all(not {x, i} <= r for x, i in p.items()))
    prices = []
    for w in sets(j):
        choices = [[(a, b) for a, b in combinations(q, 2)
                    if not any({a, b} <= s for s in (t, set(p), j))]
                   for q in fs if not q & w]
        for pairs in product(*choices):
            v, r = flow(t, p, j-w, pairs)
            assert safe(r, fs) and len(r) <= best
            prices.append((len(w), v))
    cost = min(a+b for a, b in prices)
    assert best == len(t)+len(j)-cost
    fixed = min(b for a, b in prices if not a)
    assert cost <= fixed <= 2*cost
    return fixed, cost


def cubes(q, length):
    words = list(product([0, 1], repeat=q))
    shores = [{(s, w) for w in words} for s in range(2)]
    t, p = set(), {}
    e = list(product(*shores))
    for s, shore in enumerate(shores):
        gate = ('gate', s)
        p[gate] = ('leaf', s, 0)
        for k in range(2):
            t.add(('leaf', s, k))
            e.append((gate, ('leaf', s, k)))
        for z in shore:
            f = ('f', z)
            t.add(f)
            e.extend([(gate, f), (gate, z), (z, f)])
        for b in range(q):
            for i in range(length):
                a, x = ('t', s, b, i), ('p', s, b, i)
                t.add(a)
                p[x] = a
                e.append((a, x))
                if i:
                    e.append((('p', s, b, i-1), a))
            for z in shore:
                e.append((z, ('t', s, b, 0) if z[1][b] else x))
    u = set.union(*shores)
    g = nx.Graph(e)
    triangles = [set(c) for c in nx.enumerate_all_cliques(g) if len(c) >= 3]
    assert len(triangles) == len(u) and all(len(c) == 3 for c in triangles)
    marked = {frozenset(ab) for c in triangles for ab in combinations(c, 2)}
    assert not g.subgraph(t).number_of_edges()
    for shore in shores:
        for j in sets(shore):
            pairs = [(a, b) for a, b in e if {a, b} <= t | set(p) | j
                     and frozenset((a, b)) not in marked]
            pairs += [(('gate', z[0]), ('f', z)) for z in j]
            val, r = flow(t, p, j, pairs)
            varying = sum(len({z[1][i] for z in j}) > 1 for i in range(q))
            assert val <= varying and all(not c <= r for c in triangles)
            if j == shore:
                assert val == q
            # Compare the direct per-bit vacancy bound with the full shore.
            assert len(j)-varying <= len(shore)-q


if __name__ == '__main__':
    rng = Random(151)
    t, p, j = set('ab'), {'x': 'a', 'y': 'b'}, set('uvw')
    assert compare(t, p, j, forbidden(set('abxyuvw'),
                   ['ua', 'uy', 'vx', 'wb', 'ax', 'by'])) == (2, 1)
    for _ in range(60):
        options = dict(list(p.items())[:rng.choice([1, 2])])
        v = t | set(options) | j
        edges = [(a, b) for a, b in combinations(sorted(v), 2)
                 if not any({a, b} <= s for s in (t, set(options), j))
                 and rng.random() < .42]
        compare(t, options, j, forbidden(v, edges))
    cubes(2, 1)
    cubes(3, 4)
    print('Projection optima, reconstructed cuts, double charge and cube checks passed.')
