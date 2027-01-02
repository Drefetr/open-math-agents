"""Small exact regressions for PriorityReturns.md."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from cut_rewiring import conflicts, edge, powers, rank
from conditional_shadows import project, shadow
from private_cuts import graph


def decisions(w, h, graphs):
    return {i: {p: p in f for p in h-graph(w, f)[2]} for i, f in graphs.items()}


def merge(h, rules, order):
    return {p for p in h if next((rules[i][p] for i in order if p in rules[i]), True)}


def chance(sides, rules, rates):
    active = {i for i, row in rules.items() if sides & row.keys()}
    if not active:
        return Q(1)
    return sum(rates[i]*chance(sides-rules[i].keys(), rules, rates)
               for i in active if all(rules[i].get(p, True) for p in sides)) / sum(
                   rates[i] for i in active)


def greedy(required, rules):
    unresolved = set(required)
    available = set(rules)
    while unresolved:
        legal = {i for i in available if all(rules[i].get(p, True) for p in unresolved)}
        if not legal:
            return False
        i = min(legal)
        available.remove(i)
        unresolved -= rules[i].keys()
    return True


def verify(v, e, erased, check_rank=False):
    roots = set(erased)
    bad = conflicts(v, e)
    w, rows = project(v, bad, frozenset(roots))
    assert w == v-roots
    h = shadow(w, rows)
    required = {p for p in rows if len(p) == 2}
    tri = graph(w, h)[1]
    tests = {t: {edge(x, y) for x, y in combinations(t, 2)}-required
             for t in tri if t not in rows}
    graphs = {}
    for i, lost in erased.items():
        private = {p for p in e-lost if i not in p}
        blocks = conflicts(v-{i}, private)
        assert all(any(b <= c-{i} for b in blocks) for c in bad)
        graphs[i] = private & h
    rules = decisions(w, h, graphs)
    rates = {i: Q(i+1) for i in roots}
    probabilities = {t: Q(0) for t in tests}
    ok = False
    for order in permutations(roots):
        prob = prod(rates[i]/sum(rates[k] for k in order[j:])
                    for j, i in enumerate(order))
        out = merge(h, rules, order)
        _, _, marked = graph(w, out)
        assert all(p not in marked for row in rules.values() for p in row)
        ok |= required <= out
        restored = out | required
        broken = graph(w, restored)[1]-rows
        assert broken <= tests.keys()
        for t in broken:
            probabilities[t] += prob
        for cut in powers(w) if broken else [set()]:
            if not all(t & cut for t in broken):
                continue
            final = {p for p in restored if not p & cut}
            blocks = conflicts(w-cut, final)
            assert all(any(b <= c for b in blocks) for c in rows if not c & cut)
        if check_rank:
            assert not broken and rank(w, restored) == 8
    assert ok == greedy(required, rules)
    assert probabilities == {t: chance(s, rules, rates) for t, s in tests.items()}
    return probabilities, w, set.intersection(*graphs.values())


def cyclic():
    # Core 0..2, x 3..5, t 6..8, roots 9..11, leaves 12..17.
    v, e, repairs = set(range(18)), set(), {}
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        for t in [(i, j, i+3), (i, i+3, i+9), (i+3, j, i+6)]:
            e.update(edge(a, b) for a, b in combinations(t, 2))
        e.update([edge(i+3, i+12), edge(i+6, i+15)])
        repairs[i+9] = {edge(i, j), edge(j+3, k)}
    graph(v, e)
    # Leaf pairs can be replaced by the leaves in any optimum.
    core = set(range(12))
    bad = conflicts(v, e)
    assert max(len(s)+6-len(s & set(range(3, 9))) for s in powers(core)
               if not any(p <= s for p in bad)) == 11
    prob, w, common = verify(v, e, repairs, True)
    assert len(prob) == 3 and not any(prob.values()) and rank(w, common) == 9
    print('Original 11, intersection 9, every priority 8.')


def races():
    v, e = set(range(8)), set()
    for t in [(0, 1, 2), (0, 2, 3), (1, 2, 4), (0, 1, 5)]:
        e.update(edge(a, b) for a, b in combinations(t, 2))
    repairs = {5: {edge(0, 2), edge(1, 4)}, 6: {edge(0, 1), edge(0, 3)}, 7: {edge(1, 2), edge(0, 5)}}
    p, _, _ = verify(v, e, repairs)
    value = p[frozenset({0, 1, 2})]
    assert 0 < value < Q(7, 21)
    print('Exact bad-triangle probability:', value)
    # Three competing requirements on the central triangle.
    for t in [(0, 2, 6), (1, 2, 7)]:
        e.update(edge(a, b) for a, b in combinations(t, 2))
    repairs = {5: {edge(0, 2), edge(1, 2)}, 6: {edge(1, 2), edge(0, 1)},
               7: {edge(0, 2), edge(0, 1)}}
    # Outer triangles must lose their support as well for a kept side to be bare.
    repairs[6].add(edge(0, 3))
    repairs[7].add(edge(1, 4))
    p, _, _ = verify(v, e, repairs)
    assert p[frozenset({0, 1, 2})] == 1
    print('Three compulsory sides fail in every order.')


if __name__ == '__main__':
    cyclic()
    races()
