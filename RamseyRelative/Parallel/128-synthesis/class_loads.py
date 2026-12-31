"""Exact checks for ClassLoads.md. No optimizer or floating-point comparisons."""
from itertools import combinations, product
from cut_rewiring import edge, conflicts
from variable_copies import independent


def control():
    old = {edge(i, t) for i in range(2) for t in (2+2*i, 3+2*i)}
    old.update(edge(x, x-3) for x in (9, 10, 11))
    for i in range(2):
        for j, pair in enumerate(combinations((9, 10, 11), 2)):
            row = {2+2*i, 3+2*i, 1-i} | {x-3 for x in pair} | ({9, 10, 11}-set(pair))
            old.update(edge(12+3*i+j, x) for x in row)
    assert conflicts(range(18), old) == old
    choices = independent(range(18), old)
    assert max(map(len, choices)) == 7
    base = [1, 4, 7, 8, 10, 13, 14, 16, 17]
    edges = {edge(base.index(x), base.index(y)) for x, y in old
             if x in base and y in base}
    assert edges == {edge(int(x), int(y)) for x, y in
                     "01 06 05 17 18 24 26 28 35 36 37 38 45 47".split()}
    sets = independent(range(9), edges)
    tops = sorted("".join(map(str, sorted(s))) for s in sets
                  if not any(s < t for t in sets))
    assert tops == "023 027 034 048 078 123 125 134 146 156 257 468 5678".split()
    cover = tops[:4]+tops[5:9]+[tops[-1]]*3
    assert len(cover) == 11 and all(sum(str(x) in t for t in cover) == 4
                                   for x in range(9))
    v = [1, 1, 2, 1, 2, 1, 1, 1, 1]
    u = [int(i != 7) for i in range(9)]
    for a, cap, order in ((v, 4, 11), (u, 3, 8)):
        assert sum(a) == order
        assert max(sum(a[x] for x in t) for t in sets) == cap
    gain = dict(zip(base, [x+y for x, y in zip(u, v)]))
    assert sum(gain.values()) == 19
    assert max(sum(gain.get(i, 0) for i in s) for s in choices) == 7


def pentagon():
    edges = {edge(i, (i+1) % 5) for i in range(5)}
    sets = independent(range(5), edges)
    tops = [s for s in sets if len(s) == 2]
    assert len(tops) == 5 and all(sum(i in s for s in tops) == 2 for i in range(5))
    # Only the zero direction is orthogonal, by the odd cycle of equations.
    for z in product((-1, 0, 1), repeat=5):
        if sum(z) >= 0 and any(z):
            assert any(sum(z[i] for i in s) > 0 for s in tops)
    for t in tops:
        i, = [x for x in range(5) if all(edge(x, y) in edges for y in t)]
        outside = set(range(5))-t-{i}
        matches = set()
        for s in tops:
            if i in s:
                y, = s-{i}
                if y in outside and any(edge(x, y) in edges for x in t-s):
                    matches.add(y)
        assert all(matches-{forbidden} for forbidden in outside)


if __name__ == "__main__":
    control()
    pentagon()
    print("Induced support, 11-row certificate, order 19, transfers and strict assignments passed.")
