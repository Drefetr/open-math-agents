"""Small direct checks for TemplateForcing.md. No assumption of extremality."""
from collections import Counter
import networkx as nx
from cut_rewiring import edge, powers, safe, rank
from forced_rows import inside, local
from private_cuts import graph


def wiring(neighbours, roots, exterior, template, lists):
    # Clause notation: (contact, required Boolean value).
    clauses = []
    for i, p in lists:
        clauses.append([((i, x), True) for x in p])
    for i in roots:
        for p in inside(exterior, neighbours[i]):
            clauses.append([((i, x), False) for x in p])
    for i, j in template:
        for x in neighbours[i] & neighbours[j]:
            clauses.append([((i, x), False), ((j, x), False)])
    implications = nx.DiGraph()
    for clause in clauses:
        a, x = clause[0]
        b, y = clause[-1]
        implications.add_edge((a, not x), (b, y))
        implications.add_edge((b, not y), (a, x))
    dag = nx.condensation(implications)
    order = {lit: k for k, c in enumerate(nx.topological_sort(dag))
             for lit in dag.nodes[c]['members']}
    if any(order[v, True] == order[v, False] for v, _ in order):
        return None
    chosen = {v for v, _ in order if order[v, True] > order[v, False]}
    assert all(any((v in chosen) == val for v, val in clause) for clause in clauses)
    return {edge(i, x) for i, x in chosen}


def check(g, roots, template, stats):
    v = set(g)
    e = {edge(x, y) for x, y in g.edges}
    n, _, marked = graph(v, e)
    assert not inside(e, roots) and not graph(roots, template)[1]
    w = v-roots
    cap = rank(v, e)
    ext = inside(e, w)
    links = {i: inside(ext, n[i]) for i in roots}
    bare = {i: {x for x in n[i] if edge(i, x) not in marked} for i in roots}
    full = {(i, p) for i in roots for p in links[i] | {frozenset([x]) for x in bare[i]}}
    choices = [k for k in powers(roots) if not inside(template, k)]
    a = max(map(len, choices))
    assert full
    possible = [s for s in safe(v, e) if s <= w]
    initial = safe(w, ext)

    def excess(s, k, lists):
        return len(s)+len(k) > cap and not any(i in k and p <= s for i, p in lists)

    def thin(family):
        tests = [(s, k) for s in family for k in choices if len(s)+len(k) == cap+1]
        result = full.copy()
        assert not any(excess(s, k, result) for s, k in tests)
        for entry in sorted(full, key=lambda b: (b[0], sorted(b[1]))):
            less = result-{entry}
            if not any(excess(s, k, less) for s, k in tests):
                result = less
        for i, p in result:
            s, k = next((s, k) for s, k in tests if excess(s, k, result-{(i, p)}))
            assert i in k and p <= s and cap-len(s) < a
            ambient = max(len(t) for t in safe(v, e) if t <= s | k)
            assert 0 <= cap-ambient <= cap-len(s)
            stats['private'] += 1
        return result

    lists = thin(initial)
    contacts = wiring(n, roots, ext, template, lists)
    if contacts is None:
        stats['inconsistent'] += 1
    else:
        out = ext | template | contacts
        assert graph(v, out)[2] <= ext and rank(v, out) <= cap
        stats['installations'] += 1
    if any(n[i] & n[j] for i, j in template):
        stats['overlaps'] += 1
        return

    terminal = thin(possible)
    for i in roots:
        bank = [t for t in safe(v-{i}, {p for p in e if i not in p})
                if len(t) == cap and not bare[i] & t
                and not inside(template, (t & roots) | {i})]
        q = {p for j, p in terminal if j == i and len(p) == 2}
        assert all(inside(q, t) for t in bank)
        for p in list(q):
            if all(inside(q-{p}, t) for t in bank):
                q.remove(p)
        forced, row = local(links[i], q)
        out = {p for p in e if i not in p} | template | {
            edge(i, x) for x in forced | row | bare[i]}
        assert rank(v, out) <= cap and graph(v, out)[2] <= marked
        for p in q:
            t = max((t for t in bank if inside(q, t) == {p}), key=lambda t: len(t & roots))
            d, s = t & roots, t-roots
            assert len(d) < a
            stats['private tops'] += 1
            for u in choices:
                if u & (d | {i}) or inside(template, u | {i}):
                    continue
                y = {x for x in d if any(edge(x, j) in template for j in u)}
                for z in powers(s):
                    if any(bare[j] & (s-z) or inside(links[j], s-z) for j in u):
                        continue
                    assert len(u) <= len(y)+len(z)-bool(z)
                    stats['physical comparisons'] += bool(u)


if __name__ == "__main__":
    counts = Counter()
    g = nx.icosahedral_graph()
    check(g, {0}, set(), counts)
    j = min(set(g)-set(g[0])-{0})
    check(g, {0, j}, set(), counts)
    far = max(g, key=nx.single_source_shortest_path_length(g, 0).get)
    check(g, {0, far}, {edge(0, far)}, counts)
    # Symmetric thinning chooses the same bare point for both roots.
    # Different lists would permit disjoint rows in this example.
    overlap = nx.complete_bipartite_graph(2, 3)
    overlap.add_edges_from([(0, 5), (0, 6), (5, 6), (5, 7)])
    before = counts['inconsistent']
    check(overlap, {0, 1}, {edge(0, 1)}, counts)
    assert counts['inconsistent'] == before+1
    assert rank(set(overlap), {edge(*p) for p in overlap.edges}) == 5
    assert rank(set(overlap), {edge(0, 1), edge(0, 2), edge(1, 3),
                              edge(5, 6), edge(5, 7)}) == 5
    assert wiring({i: set(overlap[i]) for i in (0, 1)}, {0, 1},
                  {edge(x, y) for x, y in overlap.edges if min(x, y) >= 2},
                  {edge(0, 1)}, {(0, frozenset([2])), (1, frozenset([3]))}) is not None
    check(nx.disjoint_union(nx.wheel_graph(6), nx.path_graph(3)),
          {0, 6, 8}, {edge(0, 6), edge(0, 8)}, counts)
    assert all(counts[k] for k in ('inconsistent', 'installations', 'private tops',
                                    'overlaps', 'physical comparisons'))
    print(dict(counts))
