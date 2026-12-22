"""Set-based seven-P replay with a generated triangle-free graph atlas."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
import sys


M = 7
V = tuple(range(M))
P = frozenset(V)
U = frozenset(range(M, 2*M))
H = P | U


def independent_sets(graph):
    for n in range(len(graph)+1):
        for a in combinations(range(len(graph)), n):
            group = frozenset(a)
            if all(not graph[i] & group for i in group):
                yield group


def color_orders(colors):
    groups = tuple(tuple(i for i, c in enumerate(colors) if c == k) for k in sorted(set(colors)))
    for blocks in product(*(permutations(g) for g in groups)):
        yield tuple(v for group in blocks for v in group)


def canonical(graph):
    return min(sum(1 << i for i, (v, w) in enumerate(combinations(order, 2)) if w in graph[v])
               for order in color_orders(tuple(map(len, graph))))


def atlas():
    level = [()]
    for n in range(M):
        next_level = {}
        for graph in level:
            for group in independent_sets(graph):
                created = tuple(row | {n} if i in group else row for i, row in enumerate(graph)) + (group,)
                # Include the degrees so the same adjacency bits at differing
                # degree partitions never get treated as a shared label.
                key = tuple(sorted(map(len, created))), canonical(created)
                next_level.setdefault(key, created)
        level = list(next_level.values())
    return level


def automorphisms(graph):
    degrees = tuple(map(len, graph))
    sorted_by_degree = tuple(sorted(V, key=lambda i: degrees[i]))
    for order in color_orders(degrees):
        renamed = dict(zip(sorted_by_degree, order))
        if all({renamed[j] for j in graph[i]} == graph[renamed[i]] for i in V):
            yield tuple(renamed[i] for i in V)


def p_data(graphs, counts):
    result = defaultdict(list)
    for p_graph in graphs:
        e = tuple(5-len(row) for row in p_graph)
        if not all(0 <= i <= 4 for i in e):
            continue
        counts['pGraphs'] += 1
        nonedges = [(p, q, len(p_graph[p] & p_graph[q])) for p, q in combinations(V, 2) if q not in p_graph[p]]
        if any(sum(max(0, d-2) for a, b, d in nonedges if p in (a,b)) > 4-e[p] for p in P):
            continue
        counts['pRaw'] += 1
        groups = defaultdict(list)
        for mask in independent_sets(p_graph):
            if all(e[p] for p in mask):
                excess = sum(max(0, len(mask & p_graph[p])-2) for p in P-mask)
                groups[len(mask)].append((mask, excess))
        result[sum(e)].append((p_graph, e, sum(i*i for i in e), nonedges, groups))
    return result


def profiles(u_graph, minima):
    degree = tuple(map(len, u_graph))
    options = []
    for d in degree:
        for_vertex = []
        for k in range(10-d):
            c = min(6, 9-d-k)
            for_vertex.append((k, c, k*(c-5), k*(c+d+2)))
        options.append(for_vertex)
    suffix = [{0: (0, 0)}]
    for values in reversed(options):
        calculated = {}
        for o, (partial_d, partial_w) in suffix[-1].items():
            for k, _, d, w in values:
                high_d, high_w = calculated.get(k+o, (-1e6, -1e6))
                calculated[k+o] = max(high_d, partial_d+d), max(high_w, partial_w+w)
        suffix.append(calculated)
    autos = tuple(automorphisms(u_graph))

    def assign(k, c, I, D, W):
        possible = suffix[M-len(k)]
        if not any(total-I in possible and D+possible[total-I][0] >= 0 and W+possible[total-I][1] >= target
                   for total, target in minima.items()):
            return
        if len(k) == M:
            if all(tuple(k[i] for i in a) >= k for a in autos):
                yield k, c, I, W
            return
        for x, y, d, w in options[len(k)]:
            yield from assign(k+(x,), c+(y,), I+x, D+d, W+w)

    yield from assign((), (), 0, 0, 0)


def cuts(data, u_graph, k, c, budget, counts):
    p_graph, e, squares, pairs, masks = data
    budget -= squares
    if budget < 0 or any(v not in masks for v in k):
        return
    order = sorted(V, key=lambda i: len(masks[k[i]]))
    remaining = list(e)
    placed = {}
    incidence = [set() for _ in P]
    d = [0] * M
    b = [x+y+len(row) for x, y, row in zip(k, c, u_graph)]

    def tests(graph):
        for p in P:
            chosen = incidence[p]
            grade_sum = 10*len(p_graph[p])+sum(b[u] for u in chosen)
            outside = H-graph[p]-{p}
            crosses = [len(graph[w] & graph[p]) for w in outside]
            if sum(max(0, 2-val) for val in crosses) > d[p]:
                return False
            if sum(max(0, val-2) for val in crosses) > grade_sum-46:
                return False
        return True

    def assign(i, slack):
        if i == M:
            counts['fullCuts'] += 1
            high_graph = tuple(p_graph[p] | {M+u for u in incidence[p]} for p in P) + tuple(
                placed[u] | {M+w for w in u_graph[u]} for u in V
            )
            if tests(high_graph):
                counts['stars'] += 1
            return
        u = order[i]
        own_mandatory = {p for p in P if remaining[p] >= M-i}
        blocked = frozenset().union(*(placed[w] for w in u_graph[u] if w in placed))
        for mask, excess in masks[k[u]]:
            if excess > slack or not own_mandatory <= mask or mask & blocked or any(not remaining[p] for p in mask):
                continue
            placed[u] = mask
            for p in mask:
                remaining[p] -= 1
                d[p] += c[u]-5
                incidence[p].add(u)
            if all(d[p]+remaining[p] >= 0 for p in P) and sum(2*max(0, 2-old-len(incidence[p]&incidence[q])-
                                                                  min(remaining[p],remaining[q]))
                                                               for p,q,old in pairs) <= slack-excess:
                assign(i+1, slack-excess)
            for p in mask:
                remaining[p] += 1
                d[p] -= c[u]-5
                incidence[p].remove(u)
            placed.pop(u)

    assign(0, budget)


if __name__ == '__main__':
    graphs = atlas()
    if '--atlas' in sys.argv:
        print(json.dumps([[(a,b) for a,b in combinations(V,2) if b in g[a]] for g in graphs]))
        sys.exit(0)
    counts = Counter(atlas=len(graphs), stars=0)
    p = p_data(graphs, counts)
    minimum = {I: 98+min(a[2] for a in data) for I, data in p.items()}
    for u in graphs:
        for k, c, I, W in profiles(u, minimum):
            counts['profiles'] += 1
            for data in p[I]:
                cuts(data, u, k, c, W-98, counts)
    print(dict(counts), flush=True)
    assert counts['stars'] == 0
