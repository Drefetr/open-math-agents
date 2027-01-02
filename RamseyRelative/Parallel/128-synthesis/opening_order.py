"""Direct checks for OpeningOrder.md. Uses only small controls."""
from collections import Counter
from itertools import combinations
import networkx as nx
from cut_rewiring import edge, powers, safe
from private_cuts import graph
from forced_rows import inside, local


def verify(g, pool, stats):
    v, e = set(g), {edge(x, y) for x, y in g.edges}
    w = v-pool
    assert not inside(e, pool)
    n, _, marks = graph(v, e)
    old = safe(v, e)
    cap = max(map(len, old))
    ext = inside(e, w)
    possible = [s for s in old if s <= w]
    links = {i: inside(ext, n[i]) for i in pool}
    bare = {i: {x for x in n[i] if edge(i, x) not in marks} for i in pool}
    answers = {s: {i for i in pool if not (s & bare[i] or inside(links[i], s))}
               for s in possible}
    deficit = {s: cap-len(s)-len(answers[s]) for s in possible}
    assert min(deficit.values()) >= 0

    def support(rows):
        f = ext | {edge(i, x) for i in pool for x in rows.get(i, n[i])}
        d = graph(v, f)[2] & ext
        return f, [s for s in possible if inside(ext, s) <= d]

    def passes(i, row, s):
        single = {x for x in row if not n[x] & row}
        return not (s & single or inside(links[i], row & s))

    def missed(rows):
        _, live = support(rows)
        return [(i, s) for i, row in rows.items() for s in live
                if not deficit[s] and i not in answers[s] and passes(i, row, s)]

    def formula(rows):
        f, live = support(rows)
        pairs = [edge(i, j) for i, j in combinations(rows, 2) if not rows[i] & rows[j]]
        for template in powers(pairs):
            if graph(set(rows), template)[1]:
                continue
            best = {}
            for t in safe(v, f | template):
                s = t & w
                best[s] = max(best.get(s, 0), len(t))
            assert set(best) == set(live)
            for s in live:
                available = {i for i in rows if passes(i, rows[i], s)}
                alpha = max(len(k) for k in powers(available) if not inside(template, k))
                assert best[s] == len(s)+len(answers[s]-rows.keys())+alpha
                if not deficit[s] and not missed(rows):
                    assert best[s] <= cap
            stats['output formulas'] += 1

    if all(not n[i] & n[j] for i, j in combinations(pool, 2)):
        for s in possible:
            assert max(len(t) for t in old if t <= s | pool) == cap-deficit[s]
            for t in old:
                if len(t) == cap:
                    assert len(t-(s | pool)) >= deficit[s]+len(answers[s]-t)
            stats['ambient ranks'] += 1

    # Check the largest feasible pool against direct tests on all subpools.
    valid, failing = [], {}
    for p in powers(pool):
        _, live = support({i: set() for i in p})
        failing[p] = set()
        for i in p:
            tests = [s for s in live if not deficit[s] and i not in answers[s]]
            if not any(bare[i] <= row and not inside(links[i], row)
                       and all(s & row for s in tests) for row in powers(n[i])):
                failing[p].add(i)
        if not failing[p]:
            valid.append(p)
    p = frozenset(pool)
    while failing[p]:
        p -= {min(failing[p])}
    assert p == set().union(*valid)
    stats['pool tests'] += len(failing)

    # Use genuine maxima only, then examine the partial rows.
    demands = {i: set() for i in pool}
    rows = {i: set(bare[i]) for i in pool}
    while True:
        f, live = support(rows)
        for i, s in missed(rows):
            if not inside(demands[i], s):
                demands[i].add(min(inside(links[i], s), key=sorted))
        for i in pool:
            fixed, chosen = local(links[i], demands[i])
            rows[i] = fixed | chosen | bare[i]
        assert set(live) <= set(support(rows)[1])
        if not missed(rows):
            break
    formula(rows)
    changed = {i for i in pool if rows[i] != n[i]}
    # All minimal subsets of these fixed switches.
    accepted = []
    for a in powers(changed):
        if not a or any(b <= a for b in accepted):
            continue
        switches = {i: rows[i] for i in a}
        f, live = support(switches)
        if missed(switches):
            continue
        accepted.append(a)
        formula(switches)
        for b in powers(a):
            if not b or b == a:
                continue
            part = {i: rows[i] for i in b}
            i, s = max(missed(part), key=lambda item: len(answers[item[1]]))
            t = s | answers[s]
            assert t in safe(v-{i}, {p for p in e if i not in p}) and len(t) == cap
            assert s not in live
            lost = inside(ext, s)-graph(v, f)[2]
            assert any(p <= n[j] for p in lost for j in a-b)
            for z in powers(s):
                if z:
                    assert len(answers[s-z]-answers[s]-{i}) < len(z)
            stats['strict cuts'] += 1


def blocks():
    pentagon = {edge(i, (i+1) % 5) for i in range(5)}
    nonedges = {edge(*p) for p in combinations(range(5), 2)}-pentagon
    block = {}
    for s in powers(range(5)):
        tips = sum(max(1, int(not p <= s)) for p in pentagon)
        paths = sum(max(int(u not in s), int(v not in s)) for u, v in nonedges)
        block[s] = len(s)+tips+paths
    assert max(block.values()) == 12
    for row in powers(range(5)):
        if not inside(pentagon, row):
            assert block[row] <= 11
            assert max(size for s, size in block.items() if not s & row) == 12
    # Reduce each group to its selected cardinality. Cross-path payments
    # then depend only on these cardinalities, including mixed groups.
    for m, h in [(2, 1), (3, 2), (6, 4), (8, 1)]:
        for r in (h, 2*h):
            totals = {0: 0}
            for _ in range(m):
                next_totals = {}
                for count, value in totals.items():
                    for k in range(r+1):
                        next_totals[count+k] = max(next_totals.get(count+k, -10**6),
                                                   value+k-count*k)
                totals = next_totals
            assert max(totals.values()) == r


if __name__ == '__main__':
    counts = Counter()
    ico = nx.icosahedral_graph()
    far = max(ico, key=nx.single_source_shortest_path_length(ico, 0).get)
    verify(ico, {0, far}, counts)
    common = nx.complete_bipartite_graph(2, 4)
    common.add_edges_from([(2, 3), (4, 5), (2, 6), (3, 6), (6, 7)])
    verify(common, {0, 1}, counts)
    assert counts['strict cuts'] >= 2
    blocks()
    print(dict(counts), 'and block calculations passed.')
