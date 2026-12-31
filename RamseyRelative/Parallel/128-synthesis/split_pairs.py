"""Local checks for SplitPairs.md. No asymptotic or Ramsey oracle."""
from fractions import Fraction
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers, matching


def stars(n):
    s = set(range(n))
    cycle = {edge(i, (i+1) % n) for i in s}
    independent = set(range(0, 2*(n//2), 2))
    tails = s-independent
    x = {i+n for i in tails}
    out = {i: set() for i in tails}
    for u, v in map(sorted, cycle):
        if u in independent:
            u, v = v, u
        out[u].add(v)
    g = cycle | {edge(i+n, j) for i in tails for j in out[i] | {i}}
    bad = conflicts(s | x, g)
    assert bad == {frozenset((i, j, i+n)) for i in tails for j in out[i]}
    assert all(out[i] for i in tails)
    for a in powers(s):
        omit = {i+n for i in tails & a if out[i] & a}
        assert len(omit) <= len(a)
        for t in powers(x):
            assert (not any(c <= a | t for c in bad)) == t.isdisjoint(omit)
            if t.isdisjoint(omit):
                assert len(a) + len(t) <= n
    return s, x, bad


def allocation(s, t, bad, limit):
    used = set()
    load = {x: 0 for x in t}
    units = []
    for c in sorted(bad, key=lambda e: (len(e), sorted(e))):
        assert c & s and c & t
        if c & used or any(load[x] == limit for x in c & t):
            continue
        used.update(c & s)
        units.append(c)
        for x in c & t:
            load[x] += 1
    full = {x for x in t if load[x] == limit}
    assert not any(c <= (s-used) | (t-full) for c in bad)
    assert limit*len(full) <= 2*len(s)
    for lost in powers(t):
        assert sum(bool(c & lost) for c in units) <= limit*len(lost)
    return {len(c & s) for c in units}


def probabilities():
    # Class numbers 2j and 2j+1 are opposite signs. Use exact probabilities.
    b, p = 2, Fraction(1, 3)
    m = 2*b
    law = {(a, c): p/m**2 + ((1-p)/m if c == a ^ 1 else 0)
           for a, c in product(range(m), repeat=2)}
    assert sum(law.values()) == 1
    events = [frozenset(row) for k in (1, 2) for row in combinations(range(4), k)]
    for target in range(m):
        prob = {row: Fraction(0) for row in events}
        joint = {}
        for left, right in product(law, repeat=2):
            labels = left + right
            w = law[left]*law[right]
            hit = [e for e in events if all(labels[i] == target for i in e)]
            for e in hit:
                prob[e] += w
            for pair in combinations(hit, 2):
                joint[pair] = joint.get(pair, 0) + w
        assert min(prob.values()) == p/m**2
        for e, f in combinations(events, 2):
            if {i//2 for i in e}.isdisjoint(i//2 for i in f):
                assert joint.get((e, f), 0) == prob[e]*prob[f]


def container(s, graph, r, inside):
    live = set(product(range(2), s))
    record = set()
    while live:
        links = {(i, x): {(j, y) for j, y in live if i != j and edge(x, y) in graph}
                 for i, x in live}
        pivot = max(live, key=lambda v: (len(links[v]), v))
        if len(links[pivot]) < r:
            break
        if pivot in inside:
            record.add(pivot)
            live -= links[pivot]
        live.remove(pivot)
    return record, live | record


def rectangles():
    s, tips, bad = stars(7)
    left = {0, 2, 4}
    right = s-left
    count = 0
    for lost in [set()] + [{t} for t in tips]:
        graph = {row & s for row in bad if row.isdisjoint(lost)}
        alpha = max(len(a) for a in powers(s) if not any(e <= a for e in graph))
        assert alpha <= len(s)-len(tips)+len(lost)
        empty = 0
        for a, b in product(powers(s), repeat=2):
            if any(edge(x, y) in graph for x in a for y in b):
                continue
            empty = max(empty, len(a & left)+len(b & right))
            inside = {(0, x) for x in a} | {(1, y) for y in b}
            record, cover = container(s, graph, 2, inside)
            assert inside <= cover and len(cover) <= len(s)+2*alpha
            assert container(s, graph, 2, record) == (record, cover)
            assert all(sum(i != j and edge(x, y) in graph for j, y in cover) < 2
                       for i, x in cover)
            count += 1
        cross = {e for e in graph if e & left and e & right}
        assert len(matching(cross)) == len(s)-empty
    return count


if __name__ == "__main__":
    print("Empty rectangles and record reconstruction:", rectangles())
    probabilities()
    kinds = set()
    for n in range(4, 12):
        s, t, bad = stars(n)
        for cap in (1, 2, 3):
            kinds.update(allocation(s, t, bad, cap))
    kinds.update(allocation({0, 1}, {2, 3, 4},
                            {edge(0, 2), frozenset((1, 3, 4))}, 1))
    assert kinds == {1, 2}
    print("Star caps and omissions, saturated allocations, losses and exact release laws passed.")
