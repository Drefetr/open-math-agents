"""Finite checks of MarginalPrices.md. Run with Python assertions enabled."""
from itertools import combinations, product
from fractions import Fraction

from boundary_gain import conflicts, points, subsets


def graph_edges(v, mask):
    return [e for i, e in enumerate(map(sum, combinations(points(v), 2))) if mask >> i & 1]


def independent(w, edges):
    return all(e & w != e for e in edges)


def check_encoding():
    count = 0
    for mask in range(64):
        row = 15
        graph = graph_edges(row, mask)
        outside = 0
        edges = []
        for x, y in combinations(points(row), 2):
            if x | y in graph:
                continue
            a = 1 << (4 + outside.bit_count())
            b = 2*a
            outside |= a | b
            edges.extend([x | a, a | b, b | y])
        f = outside.bit_count()//2
        ranks = {}
        for j in subsets(row):
            ranks[j] = max((j | w).bit_count() for w in subsets(outside)
                           if independent(j | w, edges))
            assert ranks[j] == f + j.bit_count() - sum(
                x | y not in graph for x, y in combinations(points(j), 2))
        for labels in product(range(4), repeat=4):
            lab = dict(zip(points(row), labels))
            proper = all(len({lab[x] for x in points(e)}) == 2 for e in graph)
            assert proper == all(len({lab[x] for x in points(j)}) >= ranks[j]-f
                                 for j in ranks)
            count += 1
    print(count, "encoding colourings")


def check_moves():
    v = 15
    moves = merges = profiles = 0
    for mask in range(63):
        edges = graph_edges(v, mask)
        safe = {}
        bare = {}
        for w in subsets(v):
            bans = conflicts(w, edges)
            safe[w] = [t for t in subsets(w) if independent(t, bans)]
            bare[w] = [e for e in bans if e.bit_count() == 2]
        for w in subsets(v):
            for row in subsets(w):
                if not independent(row, edges):
                    continue
                for values in product(range(2), repeat=row.bit_count()):
                    if set(values) != {0, 1}:
                        continue
                    groups = [sum(x for x, c in zip(points(row), values) if c == i)
                              for i in range(2)]
                    def q(t):
                        return sum(bool(t & g) for g in groups)
                    base = max(t.bit_count()-q(t) for t in safe[w])
                    pairs = set()
                    reps = set()
                    for t in safe[w]:
                        chosen = [next(points(g & t)) for g in groups if g & t]
                        r = t.bit_count() - base
                        if r == 2:
                            pairs.add(sum(chosen))
                            reps.add(sum(chosen))
                    cover = min((z for z in subsets(row) if all(e & z for e in pairs)),
                                key=int.bit_count)
                    assert all(t.bit_count()-int(bool(t & row)) <= base for t in safe[w ^ cover])
                    merges += 1
                    for m in range(3):
                        cost = sum(max(0, 1-Fraction(m, 1+sum(bool(e & x) for e in reps)))
                                   for x in points(row))
                        smallest = sorted(g.bit_count() for g in groups)
                        cost = min(cost, sum(smallest[:2-m]))
                        if m == 1:
                            assert cover.bit_count() <= cost
                        elif m == 0:
                            assert row.bit_count() <= cost
                            assert max(t.bit_count() for t in safe[w ^ row]) <= base
                        else:
                            assert cost == 0
                            assert all(t.bit_count()-q(t) <= base for t in safe[w])
                        profiles += 1
                    for u in subsets(v ^ w):
                        if not u or not independent(u, edges):
                            continue
                        neighbours = sum(x for x in points(row)
                                         if any(x | y in edges for y in points(u)))
                        risks = [e for e in bare[w] if any(
                            all(x | y in edges for x in points(e)) for y in points(u))]
                        z = min((z for z in subsets(w) if z & neighbours == neighbours
                                 and all(z & e for e in risks)), key=int.bit_count)
                        assert independent((row & ~z) | u, edges)
                        assert all(t.bit_count()-q(t)-(t & u).bit_count() <= base
                                   for t in safe[(w ^ z) | u])
                        moves += 1
    print(merges, "merge checks,", profiles, "profile checks,", moves, "reinsertions")


if __name__ == "__main__":
    check_encoding()
    check_moves()
