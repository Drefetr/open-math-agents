"""Finite checks for SwitchEntropy.md, using only frozen conflicts."""
from fractions import Fraction
from itertools import product
from math import log

import networkx as nx
from cut_rewiring import conflicts, edge, powers
from adaptive_exchanges import control


def entropy(a, b):
    return 0 if not a*b else a*log((a+b)/a)+b*log((a+b)/b)


def check(base, ext, graph, pairs, blocks, charge=False):
    bad = conflicts(base | ext, graph)
    safe = lambda selected: not any(e <= selected for e in bad)
    assert safe(base) and safe(set(pairs.values()))
    assert all(len(e & base) == 2 for e in bad if e & base and e & ext)
    # Use actual safe rank for (1), before the Ramsey comparison.
    cap = max(len(a) for a in powers(base | ext) if safe(a))
    assert cap == len(base)
    indices = set().union(*blocks)
    slack = cap-len(indices)
    labels = set(range(len(blocks)))
    block = {i: j for j in labels for i in blocks[j]}
    candidates = ext-set(pairs.values())
    terminals = {pairs[i]: block[i] for i in indices}
    negative = {x: set() for x in candidates}
    for e in bad:
        if e & candidates and e & terminals.keys():
            negative[min(e & candidates)].add(terminals[min(e & terminals.keys())])
    requests = {}
    for x in candidates:
        off = {block[i] for i in indices if edge(x, pairs[i]) in graph}
        assert negative[x] <= off
        if charge:
            off = negative[x]
        clauses = [{block[i] for i in e-{x}} for e in bad
                   if x in e and e-{x} <= indices]
        if not any(c <= off for c in clauses):
            on = min((u for u in powers(labels-off) if all(u & c for c in clauses)),
                     key=len)
            requests[x] = on, off
    counts = [(sum(j in a for a, b in requests.values()),
               sum(j in b for a, b in requests.values())) for j in labels]
    probs = [Fraction(a, a+b) if a+b else Fraction(1, 2) for a, b in counts]
    total = Fraction()
    peak = 0
    for bits in powers(labels):
        chosen = {pairs[i] if block[i] in bits else i for i in indices}
        assert safe(chosen)
        accepted = {x for x, (a, b) in requests.items() if a <= bits and not b & bits}
        for group in powers(accepted):
            if safe(group):
                assert safe(group | chosen) and len(group) <= slack
        peak = max(peak, len(accepted))
        weight = Fraction(1)
        for j in labels:
            weight *= probs[j] if j in bits else 1-probs[j]
        total += weight*len(accepted)
    if requests:
        h = sum(entropy(a, b) for a, b in counts)
        size = len(requests)
        assert size*log(size/float(total)) <= h+1e-9
        assert total <= peak
        assert h <= entropy(sum(a for a, b in counts), sum(b for a, b in counts))+1e-9
    return len(candidates)-len(requests), len(requests), peak


def separate(g, limit):
    h = g.copy()
    for part in list(nx.connected_components(g)):
        cycles = nx.cycle_basis(g.subgraph(part))
        assert len(cycles) <= 1
        if len(part) > limit and cycles:
            h.remove_node(cycles[0][0])
    for part in list(nx.connected_components(h)):
        if len(part) <= limit:
            continue
        tree = nx.bfs_tree(h, next(iter(part)))
        sizes = {}
        for v in reversed(list(nx.topological_sort(tree))):
            sizes[v] = 1+sum(sizes[w] for w in tree.successors(v))
            if sizes[v] > limit:
                sizes[v] = 0
                h.remove_node(v)
    assert all(len(c) <= limit for c in nx.connected_components(h))
    assert (len(g)-len(h))*(limit+1) <= 2*len(g)


def opposing():
    # Four disjoint base edges. Two paired owners, two candidates
    # with private link edges, and a bare contact from 11 to 9.
    base, ext = set(range(8)), set(range(8, 12))
    graph = {edge(i, i+1) for i in range(0, 8, 2)}
    for y, row in [(8, (0, 1)), (9, (2, 3)), (10, (0, 1, 4, 5)), (11, (6, 7))]:
        graph.update(edge(y, v) for v in row)
    graph.add(edge(11, 9))
    # Include point 1 via pairing to owner 9 and extend its row.
    graph.update({edge(9, 0), edge(9, 1)})
    return base, ext, graph


def charge_triangles():
    # Fresh private base edges ensure exact cap for every exterior graph.
    base, ext = set(range(8)), set(range(8, 12))
    g = {edge(i, i+1) for i in range(0, 8, 2)}
    for x, i in zip(sorted(ext), range(0, 8, 2)):
        g.update({edge(x, i), edge(x, i+1)})
    g.update({edge(8, 9), edge(8, 10), edge(9, 10),
              edge(9, 11), edge(10, 11)})
    # Triangles 8,9,10 and 9,10,11 have opposite splits.
    bad = conflicts(base | ext, g)
    for a, x in product([8, 9], [10, 11]):
        for bits in powers({8, 9}):
            accepted = {10, 11}
            if a in bits:
                accepted.discard(10)
            if 9 in bits:
                accepted.discard(x)
            assert not any(e <= bits | accepted for e in bad)
            # Exempt the second triangle by two-colouring its candidate pair.
            for y in {10, 11} - ({10} if a in bits else set()):
                assert not any(e <= bits | {y} for e in bad)
    assert check(base, ext, g, {0: 8, 2: 9}, [{0}, {2}], True) == (0, 2, 2)


if __name__ == '__main__':
    charge_triangles()
    s, o, g = control()
    pairs = {i: i+8 for i in range(4)}
    assert check(s, o, g, pairs, [{0, 2}, {1, 3}]) == (1, 0, 0)
    assert check(s, o, g, pairs, [{0}, {1}]) == (0, 1, 1)
    assert check(*opposing(), {0: 8, 1: 9}, [{0, 1}]) == (0, 2, 1)
    for graph in [nx.path_graph(401), nx.cycle_graph(401), nx.star_graph(401),
                  nx.balanced_tree(2, 8), nx.lollipop_graph(3, 401)]:
        for limit in (1, 3, 10, 50, 500):
            separate(graph, limit)
    print("Switch prices, opposing instructions and separators passed")
