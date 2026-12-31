"""Small direct checks and long attachment tests for AbsorbingCycles.md."""
from fractions import Fraction
from itertools import combinations
import networkx as nx
from cut_rewiring import conflicts, edge, powers


def covers(link, general=False):
    points = set().union(*link)
    if general:
        return [p for p in reversed(powers(points)) if p and all(e & p for e in link)]
    options = [frozenset(c) for j in (1, 2) for c in combinations(sorted(points), j)
               if all(e.intersection(c) for e in link)]
    if link and not options:
        assert len(points) == len(link) == 5
        options = [frozenset(c) for c in combinations(sorted(points), 3)
                   if all(e.intersection(c) for e in link)]
        assert len(options) == 5
    return options


def assign(points, owners, chosen, free):
    # Recompute an injection using only stored covers, testing the invariant.
    graph = nx.Graph()
    left = {('y', y) for y in owners}
    graph.add_nodes_from(left)
    for y in owners:
        graph.add_edges_from((('y', y), v) for v in chosen[y] if v != free)
    mate = nx.bipartite.maximum_matching(graph, top_nodes=left)
    assert all(t in mate for t in left)
    assert {mate[t] for t in left} == points-{free}
    return {mate[t]: t[1] for t in left}


def run(a, links, limit, bound, deficit, bad=None, reverse=False, general=False):
    parts = {v: {v} for v in a}
    tree = nx.Graph()
    tree.add_nodes_from(a)
    components = [(set([v]), set()) for v in sorted(a)]
    chosen = {}
    options = {y: covers(link, general) for y, link in links.items()}
    counts = [0]*max(5, len(a)+2)

    def choices():
        for i, (d, ys) in enumerate(components):
            if len(d) == len(ys) or len(d) > limit:
                continue
            for y in links.keys()-chosen.keys():
                for k in options[y]:
                    if k & d and len(k-d) <= 1:
                        yield i, y, k

    while True:
        moves = list(choices())
        if not moves:
            break
        i, y, k = moves[-1 if reverse else 0]
        chosen[y] = k
        d, ys = components.pop(i)
        ys.add(y)
        counts[len(k)-1] += 1
        if k-d:
            v, = k-d
            j = next(j for j, (r, _) in enumerate(components) if v in r)
            r, rs = components.pop(j)
            src = next(i for i in tree if parts[i] == d)
            dst = next(i for i in tree if v in parts[i])
            if len(r) <= limit:
                parts[dst] = r | d
                tree.remove_node(src)
            else:
                tree.add_edge(src, dst)
                counts[-1] += 1
            d, ys = d | r, ys | rs
        components.append((d, ys))
        if bad is not None:
            for free in (d if len(ys) < len(d) else [None]):
                assign(d, ys, chosen, free)
    assert nx.is_forest(tree) and all(len(parts[i]) <= 2*limit for i in tree)
    pair, small = {}, []
    for d, ys in components:
        point = min(d) if len(ys) < len(d) else None
        pair.update(assign(d, ys, chosen, point))
        if point is not None and len(d) <= limit:
            small.append(d)
    unused = links.keys()-chosen.keys()
    h = len(small)
    if not general:
        assert h <= 19*deficit + len(a)//(limit+1)
    if bad is not None:
        p, expectation = Fraction(1, 10), 0
        prob = dict.fromkeys(unused, Fraction())
        for sub in powers(range(h)):
            u = set().union(*(small[i] for i in sub))
            touched = {y for y in unused if any(e <= u for e in links[y])}
            hit = len(touched)
            assert len(sub)-hit <= deficit
            expectation += hit*p**len(sub)*(1-p)**(h-len(sub))
            for y in touched:
                prob[y] += p**len(sub)*(1-p)**(h-len(sub))
        if not general:
            assert expectation <= 5*p*p*len(unused)
        theta = p/2
        excess = sum(max(0, pi-theta) for pi in prob.values())
        assert p*h <= deficit+theta*len(unused)+excess
        if general:
            assert excess > 0
            for y in unused:
                for d in small:
                    if any(e <= d for e in links[y]):
                        outside = [e for e in links[y] if not e & d]
                        assert any(not e & f for e, f in combinations(outside, 2))
    weight = {}
    deleted = set()
    for nodes in list(nx.connected_components(tree)):
        rooted = nx.bfs_tree(tree, next(iter(nodes)))
        for v in reversed(list(nx.topological_sort(rooted))):
            weight[v] = len(parts[v])+sum(weight[w] for w in rooted.successors(v))
            if weight[v] > bound:
                deleted.add(v)
                weight[v] = 0
    tree.remove_nodes_from(deleted)
    blocks = [set().union(*(parts[v] for v in c)) & pair.keys()
              for c in nx.connected_components(tree)]
    kept = set().union(*blocks)
    if not general:
        assert len(a)-len(kept) <= 19*deficit+2*len(a)/(limit+1)+2*limit*len(a)/(bound+1)
    for block in blocks:
        assert len(block) <= bound
        for i in block:
            assert i in chosen[pair[i]] and chosen[pair[i]] & kept <= block
    if bad is not None:
        for bits in powers(range(len(blocks))):
            selected = {pair[i] if j in bits else i for j, b in enumerate(blocks) for i in b}
            assert not any(e <= selected for e in bad)
    return counts


def cycles():
    a = set(range(8))
    g = {edge(i, j) for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                                    (1, 5), (5, 6), (6, 7), (7, 0)]}
    rows = [(0, 1), range(5), (0, 1, 5, 6, 7), (2, 3)]
    t = set(range(8, 8+len(rows)))
    for y, row in enumerate(rows, 8):
        g.update(edge(y, v) for v in row)
    bad = conflicts(a | t, g)
    assert all(len(e) == 3 and len(e & a) == 2 for e in bad)
    assert max(len(u) for u in powers(a | t) if not any(e <= u for e in bad)) == len(a)
    links = {y: {e-{y} for e in bad if y in e} for y in t}
    results = [run(a, links, l, b, len(a)-len(t), bad, rev)
               for l in (1, 2, 4, 8) for b in (2, 5, 8) for rev in (False, True)]
    assert any(row[2] for row in results)
    # No initial pair. The unused cycles can activate only across components.
    run(a, {y: links[y] for y in (9, 10)}, 3, 6, 6, bad)


if __name__ == '__main__':
    cycles()
    # The first owner joins two points. The second then has an internal
    # edge but still requires two outside points, so it remains unused.
    rows = {6: {edge(0, 1)}, 7: {edge(0, 1), edge(2, 3), edge(4, 5)}}
    graph = set.union(*rows.values())
    for owner, link in rows.items():
        graph.update(edge(owner, v) for v in set().union(*link))
    run(set(range(6)), rows, 3, 4, 4, conflicts(set(range(8)), graph),
        reverse=False, general=True)
    # Long sequence of two-centre links on disjoint base edges.
    n = 90
    links = {i: {edge(i, n+i), edge(i+1, n+i+1)} for i in range(n-1)}
    assert run(set(range(2*n)), links, 4, 13, n+1)[-1] > 50
    print("Overlapping cycles, reassignments, sampling and weighted cuts passed")
