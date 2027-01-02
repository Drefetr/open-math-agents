"""Finite checks for LiveForcing.md."""
from collections import Counter
import networkx as nx
from cut_rewiring import edge, powers, safe
from private_cuts import graph
from forced_rows import inside, ends, local


def control():
    h = nx.circulant_graph(45, [4, 7, 8, 9, 13, 16, 19])
    assert max(map(len, nx.find_cliques(h))) == 3
    stats = Counter()
    for j in nx.find_cliques(nx.complement(h), nodes=[0]):
        a = nx.Graph()
        a.add_nodes_from(h[0])
        a.add_edges_from((u, v) for u, v in h.subgraph(h[0]).edges
                         if (set(h[u]) & set(h[v])) - set(j))
        assert len(a) == 14 and nx.is_connected(a) and not nx.is_bipartite(a)
        stats[a.number_of_edges()] += 1
    assert stats == {23: 3, 24: 11, 25: 39, 26: 211, 27: 205}
    print("Independent openings through zero:", sorted(stats.items()))


def verify(g, roots, deleted, reverse, stats):
    v, edges = set(g), {edge(x, y) for x, y in g.edges}
    w = v-roots-deleted
    assert not inside(edges, roots)
    n, _, marked = graph(v, edges)
    cap = max(map(len, safe(v, edges)))
    exterior = inside(edges, w)
    base = graph(w, exterior)[2]
    links = {i: inside(exterior, n[i]) for i in roots}
    bare = {i: {x for x in n[i] & w if edge(i, x) not in marked} for i in roots}
    old, d, pairs = None, base, set()
    intrinsic = safe(w, exterior)
    possible = [s for s in safe(v, edges) if s <= w]

    def blockers(i, s):
        return {p for j, p in pairs if j == i and p <= s} | {
            frozenset([x]) for x in bare[i] & s}

    def answers(s):
        return {i for i in roots if not blockers(i, s)}

    def fits(s):
        return len(s)+len(answers(s)) <= cap

    while True:
        live = [s for s in possible if inside(exterior, s) <= d]
        if old is None:
            assert set(live) == set(intrinsic)
        extra = {(i, p) for i in roots for p in links[i] & d} - pairs
        pairs.update(extra)
        assert all(map(fits, live))
        for a in sorted(extra, key=lambda a: (a[0], sorted(a[1])), reverse=reverse):
            pairs.remove(a)
            if not all(map(fits, live)):
                pairs.add(a)
        for i, p in pairs & extra:
            witnesses = [s for s in live if blockers(i, s) == {p}
                         and len(answers(s)) == cap-len(s)]
            assert witnesses
            stats['later' if old is not None else 'initial'] += 1
            for s in witnesses:
                if old is not None:
                    assert inside(exterior, s) & (d-old)
                # Hall for all projections: even the cheapest common point
                # cover of every subfamily must have size at least its order.
                for removed in powers(s):
                    assert len(answers(s-removed)-answers(s)) <= len(removed)
        demands = {i: {p for j, p in pairs if j == i} for i in roots}
        rows = {i: local(links[i], demands[i]) for i in roots}
        new = base | set().union(*(inside(links[i], rows[i][0]) for i in roots))
        assert d <= new
        final = exterior | {edge(i, x) for i, (m, b) in rows.items()
                            for x in m | b | bare[i]}
        assert graph(w | roots, final)[2] & exterior == new
        if new == d:
            break
        stats['growth'] += 1
        old, d = d, new
    reserved = doubles = 0
    labels = set(w)
    out = exterior.copy()
    for i in roots:
        u = ends(demands[i])
        link = g.subgraph(u)
        if not u and not bare[i]:
            reserved += 1
        elif not bare[i] and nx.is_bipartite(link):
            doubles += 1
            labels.update([(i, 0), (i, 1)])
            out.add(edge((i, 0), (i, 1)))
            out.update(edge((i, bit), x) for x, bit in nx.bipartite.color(link).items())
        else:
            labels.add(i)
            out.update(p for p in final if i in p)
    assert len(labels) == len(v)-len(deleted)-reserved+doubles
    assert graph(labels, out)[2] & exterior == d
    assert max(map(len, safe(labels, out))) <= cap-reserved
    stats['runs'] += 1


def chain(m, automatic):
    # Exact reduction in section 4: each active edge needs one owner.
    links, chords = [], []
    for j in range(m):
        if j:
            u, v = sorted(chords[-1])
            path = [u] + list(range(7*j, 7*j+5)) + [v]
        else:
            path = list(range(7))
        link = {edge(a, b) for a, b in zip(path, path[1:])}
        link.add(edge(path[0], path[-1]))
        if j+1 < m:
            chords.append(edge(path[1], path[4]))
            link.add(chords[-1])
        links.append(link)
    base = set.union(*links) - set(chords)
    graph(ends(set.union(*links)), set.union(*links))
    demands = [link & base for link in links]
    active = base
    for t in range(m):
        assert set.union(*demands) == active
        assert sum(map(len, demands)) == len(active)
        # Removing any entry fails on its private two-end selection.
        for p in active:
            assert sum(p in row for row in demands) == 1
        forced = [local(link, d)[0] for link, d in zip(links, demands)]
        assert [i for i, f in enumerate(forced) if f] == list(range(1 if automatic else t+1))
        new = base | set().union(*(inside(link, f) for link, f in zip(links, forced)))
        if new == active:
            return t+1
        assert new-active == {chords[t]}
        demands[t if automatic else t+1].add(chords[t])
        active = new
    raise AssertionError("Closure did not stop")


if __name__ == '__main__':
    control()
    counts = Counter()
    for g in [nx.icosahedral_graph(), nx.wheel_graph(6), nx.cycle_graph(7)]:
        for i in (0,):
            other = min(set(g)-set(g[i])-{i}, default=None)
            for roots in [{i}] + ([{i, other}] if other is not None else []):
                for deleted in [set(), {min(set(g)-roots)}]:
                    for reverse in [False, True]:
                        verify(g, roots, deleted, reverse, counts)
    print(dict(counts))
    for m in [2, 5, 17]:
        assert chain(m, False) == m and chain(m, True) == 2
    print("Shared chord policies passed.")
