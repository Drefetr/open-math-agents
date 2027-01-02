"""Exact small controls for PrioritySites.md."""
from itertools import combinations, permutations
from cut_rewiring import edge, conflicts, safe, rank, powers, matching
from private_cuts import graph
from priority_returns import merge


def check(v, edges, losses, order, z=frozenset()):
    roots = set(order)
    w = v-roots
    n, triangles, marked = graph(v, edges)
    assert all(len(t & roots) <= 1 for t in triangles)
    assert not any(p <= roots for p in edges)
    original = conflicts(v, edges)
    rules = {}
    for i in order:
        domain = {p for p in edges if i not in p}
        f = domain-losses[i]
        bad = conflicts(v-{i}, f)
        assert all(any(b <= c for b in bad) for c in original if i not in c)
        assert all(t-{i} in bad for t in triangles if i in t)
        rules[i] = {p: p in f for p in domain-graph(v-{i}, f)[2]}
    k = merge({p for p in edges if p <= w}, rules, order)
    old = w-z
    final = {p for p in k if p <= old}
    choices = safe(old, final)
    cap = rank(v, edges)
    large = [t for t in choices if len(t) > cap-len(roots)]
    reserved, sites, doubles = set(), {}, set()
    for pos, i in enumerate(order):
        singles = {p-{i} for p in edges-marked if i in p}
        lost = {t-{i} for t in triangles if i in t and t-{i} not in k}
        row = set().union(*singles)
        for x in w & n[i]:
            p = edge(i, x)
            if next((rules[j][p] for j in order[:pos] if p in rules[j]), False):
                row.add(x)
        assert not any(p <= row for p in k)
        assert all(p & row for p in lost)
        demands = {p for p in lost | singles if any(p <= t for t in large)}
        if not demands:
            reserved.add(i)
            continue
        u = set().union(*demands)
        rows = [a for a in powers(u) if all(a & p for p in demands)
                and not any(p <= a for p in k)]
        split = next(((a, b) for a in rows for b in rows if not a & b), None)
        test = demands | {p for p in k if p <= u}
        assert bool(split) == any(all(len(p) == 2 and len(a & p) == 1
                                       for p in test) for a in powers(u))
        if split:
            doubles.add(i)
            final.add(edge((i, 0), (i, 1)))
        for j, points in enumerate(split or [row-z]):
            sites[i, j] = i
            final.update(edge((i, j), x) for x in points)
    out = old | set(sites)
    assert len(out) == len(v)-len(z)-len(reserved)+len(doubles)
    assert graph(out, final)[2] <= k
    result = safe(out, final)
    for t in result:
        assert len(t) <= cap-len(reserved)
        if t & old in large:
            decoded = (t & old) | reserved | {sites[x] for x in t-old}
            assert len(decoded) == len(t)+len(reserved)
            assert not any(p <= decoded for p in original)
    return len(reserved), len(doubles), len(out), max(map(len, result))


def controls():
    centre = {edge(i, (i+1) % 3) for i in range(3)}
    repairs = {i+3: centre-{edge(i, (i+1) % 3)} for i in range(3)}
    edges = centre | {edge(i, x) for i in repairs for p in centre-repairs[i]
                      for x in p}
    for order in permutations(repairs):
        assert check(set(range(6)), edges, repairs, order) == (1, 2, 7, 3)
    extra = edges | {edge(4, 6), edge(5, 6)}
    for order in permutations(repairs):
        for z in powers({0, 1, 2, 6}):
            score = check(set(range(7)), extra, repairs, order, z)
            if order[0] == 3 and z <= {6}:
                assert score == ((1, 2, 7, 3) if z else (1, 0, 6, 3))
    incidence = {edge(4, 6), edge(5, 6)}
    assert 2-len(matching(incidence)) == 1
    rim = {edge(i, (i+1) % 5) for i in range(5)}
    cone = rim | {edge(i, 5) for i in range(5)}
    rules = {6: rim, 5: set()}
    assert check(set(range(7)), cone, rules, (6, 5)) == (1, 0, 6, 5)
    assert check(set(range(7)), cone, rules, (5, 6)) == (2, 0, 5, 2)
    assert check(set(range(7)), cone, rules, (6, 5), {0}) == (2, 0, 4, 4)
    print("Priority sites: all controls passed, including 96 shared-bill cases.")


if __name__ == "__main__":
    controls()
