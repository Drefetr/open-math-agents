"""Finite controls for PivotForests.md."""
from itertools import product
from cut_rewiring import edge, powers, conflicts, safe


def matching(records):
    if not records:
        return 0
    (i, e), *rest = records
    return max(matching(rest),
               1+matching([(j, f) for j, f in rest if j != i and not e & f]))


def check(p, g, boards):
    v = set().union(*g)
    bad = conflicts(v, g)
    cap = max(map(len, safe(v, g)))
    assert all(not c <= p for c in bad)
    assert sum(map(len, boards)) == len(set.union(set(), *boards))
    previous = set(p)
    menus = []
    for s in boards:
        h = v - previous
        assert s in safe(h, {e for e in g if e <= h})
        previous.update(s)
        for c in bad:
            if c <= p | s:
                menus.append([(i, c-p) for i in c & p])
    bound = len(p)-sum(cap-len(s) for s in boards)//len(boards)
    sizes, singles = set(), set()
    for records in product(*menus):
        for s in boards:
            for a in powers(p):
                edges = [e for i, e in records if i in a and e <= s]
                cost = min(len(z) for z in powers(s) if all(e & z for e in edges))
                assert cost >= len(a)+len(s)-cap
        m = matching([(i, e) for i, e in records if len(e) == 1])
        singles.add(m)
        size = matching(list(records))
        sizes.add(size)
        if len(boards) == 3:
            assert size >= bound
        else:
            pairs = matching([(i, e) for i, e in records if len(e) == 2])
            assert 3*pairs >= bound-m
    if len(boards) == 1:
        def neighbours(a):
            return set().union(*(c-p for c in bad if c <= p | boards[0]
                                 and c & p <= a and len(c-p) == 1))
        assert len(p)-min(singles) == max(len(a)-len(neighbours(a)) for a in powers(p))
    print("Cap", cap, "boards", len(boards), "bound", bound, "matching", sorted(sizes))
    return bound, sizes


def triangle(g, i, j, k):
    g.update({edge(i, j), edge(j, k), edge(k, i)})


if __name__ == "__main__":
    g = set()
    for i in range(4):
        triangle(g, i, (i+1) % 4, 4+i)
    assert check(set(range(4)), g, [set(range(4, 8))]) == (2, {2, 3, 4})
    g = set()
    for i in (0, 1):
        triangle(g, i, 2+2*i, 3+2*i)
        triangle(g, 6+i, 2+2*i, 3+2*i)
        g.add(edge(6+i, 8+i))
    assert check({0, 1}, g, [{2, 3, 4, 5, 8, 9}]) == (2, {2})
    g = set()
    for i in range(3):
        triangle(g, 2*i, 2*i+1, 6+i)
    assert check(set(range(6)), g, [{6}, {7}, {8}]) == (1, {3})
