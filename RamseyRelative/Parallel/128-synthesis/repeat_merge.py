"""Independent conflict enumeration for RepeatMerge.md."""
from itertools import combinations
from fractions import Fraction
from math import comb
from cut_rewiring import conflicts, edge, powers, safe


def neighbours(edges, x):
    return {v for e in edges if x in e for v in e if v != x}


def compare(h, old, q, template, owners, rows):
    copies = {y: 100+y for y in owners}
    output = old | template | {edge(y, v) for y in q for v in rows[y]}
    for y, x in owners.items():
        output.add(edge(y, x))
        output.update(edge(copies[y], v)
                      for v in neighbours(old, x) | neighbours(template, y))
    vertices = h | q | set(copies.values())
    assert not any(all(edge(i, j) in output for i, j in combinations(four, 2))
                   for four in combinations(vertices, 4))
    bad = conflicts(vertices, output)
    assert conflicts(h, old) <= bad
    actual = {}
    for u in powers(vertices):
        if any(f <= u for f in bad):
            continue
        t = (u & h) | {owners[y] for y, z in copies.items() if z in u}
        key = (frozenset(t), u & q)
        actual[key] = max(actual.get(key, 0), len(u))
    predicted = {}
    for t in safe(h, old):
        active = {y for y, x in owners.items() if x in t}
        for j in safe(q, template):
            if any(rows[y] & t for y in j):
                continue
            closed = set(j).union(*(neighbours(template, y) for y in j))
            predicted[t, j] = len(t)+len(j)+len(active-closed)
    assert predicted == actual
    return max(actual.values())


def control(remove):
    q = {0, 1}
    owners = {0: 10, 1: 11}
    old = {edge(10, 12), edge(11, 13), edge(14, 15), edge(10, 14), edge(11, 14)}
    if not remove:
        old |= {edge(10, 16), edge(16, 17), edge(17, 11)}
    h = set().union(*old)
    a = len(h)//2
    assert compare(h, old, q, {edge(0, 1)}, owners, {y: set() for y in q}) == a+1+remove


def pentagon():
    q = set(range(5))
    template = {edge(i, (i+1) % 5) for i in q}
    choices = safe(q, template)
    for active in powers(q):
        bonus = max(len(j)+len(active-j-set().union(*(neighbours(template, y) for y in j)))
                    for j in choices)
        cover = len(active)-max(len(j) for j in choices if j <= active)
        assert len(active) <= bonus <= 2+cover
        if active <= {0, 1, 3}:
            assert bonus == 2+int({0, 1} <= active)
    # Triangle at owner 10, bare blocker at 11, extra row points.
    h = set(range(10, 17))
    old = {edge(10, 12), edge(10, 13), edge(12, 13), edge(11, 14)}
    for rows in [{y: set() for y in q}, {0: {15}, 1: {16}, 2: {15}, 3: set(), 4: {16}}]:
        compare(h, old, q, template, {0: 10, 1: 11}, rows)


def placement():
    # Exact draw probabilities under two different exclusion rules.
    pool = set(range(14))
    old = {edge(i, i+1) for i in range(0, 14, 2)}
    early = {edge(1, 2), edge(3, 5)}
    m, cap, deg = 3, 2, 1
    margin = len(pool)-(m-1)*(cap+1)
    assert 16*deg*len(early) < margin**2
    eligible = {x for x in pool if 2*deg*len(neighbours(early, x)) < margin}
    minimum = (margin+3)//4
    mass = {}

    def visit(path, prob):
        if len(path) == m:
            for pair in combinations(path, 2):
                key = frozenset(pair)
                mass[key] = mass.get(key, 0)+prob
            return
        choices = eligible-set(path)
        for x in path:
            choices -= neighbours(old, x)
        if path:
            choices -= neighbours(early, path[-1])
        assert len(choices) >= minimum
        for x in choices:
            visit(path+[x], prob/len(choices))

    visit([], Fraction(1))
    assert sum(mass.values()) == comb(m, 2)
    assert max(mass.values()) <= Fraction(comb(m, 2)*2, minimum**2)


if __name__ == "__main__":
    placement()
    control(False)
    control(True)
    pentagon()
    print("RepeatMerge: all projected fibres, critical deletion pentagon profiles and placement passed")
