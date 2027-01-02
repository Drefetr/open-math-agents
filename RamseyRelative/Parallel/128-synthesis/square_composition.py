"""Finite checks for SquareComposition.md. Standard library only."""
from itertools import combinations, product
from random import Random


def subsets(s):
    for n in range(len(s) + 1):
        for a in combinations(s, n):
            yield set(a)


def graph(n, edges):
    g = {v: set() for v in range(n)}
    for u, v in edges:
        g[u].add(v)
        g[v].add(u)
    return g


def independent(g, s):
    return all(not g[v] & s for v in s)


def extension():
    # Two squares. The last two points share contacts across blocks.
    edges = [(i+j, i+(j+1)%4) for i in (0, 4) for j in range(4)]
    g = graph(12, edges + [(10, v) for v in (0, 2, 4, 6, 8)]
              + [(11, v) for v in (3, 7, 9)])
    assert all(independent(g, row) for row in g.values())
    rows = {}
    for i in (0, 4):
        remote = set(g) - {i, i+1} - g[i] - g[i+1]
        for x, y, w in [(i, i+1, i+3), (i+1, i, i+2)]:
            rows[x] = (g[x] - {y}, {x} | (remote & g[w]))
        assert set.union(*rows[i]).isdisjoint(set.union(*rows[i+1]))
    for z in (8, 9):
        rows[z] = ({z}, g[z])
    assert all(independent(g, r) for pair in rows.values() for r in pair)
    count = 0
    for t in subsets(g):
        if not independent(g, t):
            continue
        for a, b, c, d in product((None, 0, 1), (None, 4, 5),
                                  (None, 8), (None, 9)):
            doubled = {a, b, c, d} - {None}
            if any(t & set.union(*rows[x]) for x in doubled):
                continue
            extra = {x if x >= 8 or (x ^ 1) not in t else x ^ 3
                     for x in doubled}
            assert len(extra | t) == len(t) + len(doubled)
            assert independent(g, extra | t)
            count += 1
    return count


def matching(g, left, right):
    if not left:
        return 0
    i, *rest = left
    return max([matching(g, rest, right)] +
               [1 + matching(g, rest, right - {j}) for j in g[i] & right])


def identity(g):
    direct = [0] * (len(g)//2 + 1)
    score = direct.copy()
    # Scores here include the additive independence number.
    for s in subsets(g):
        if any(len(g[i] & s) > 1 for i in s):
            continue
        h = sum(len(g[i] & s) for i in s)//2
        direct[h] = max(direct[h], len(s))
    edges = [(i, j) for i in g for j in g[i] if i < j]
    for h in range(len(score)):
        for m in combinations(edges, h):
            ends = set().union(*m)
            if len(ends) != 2*h or any(len(g[i] & ends) != 1 for i in ends):
                continue
            for chosen in product(*m):
                for s in subsets(set(g) - ends):
                    if independent(g, set(chosen) | s):
                        cost = matching(g, ends - set(chosen), s)
                        score[h] = max(score[h], 2*h + len(s) - cost)
        assert max(score[:h+1]) == max(direct[:h+1])
    return max(direct)


if __name__ == "__main__":
    print("simultaneous extensions", extension())
    assert identity(graph(10, [(i+j, i+(j+1)%5)
                               for i in (0, 5) for j in range(5)])) == 6
    rng = Random(151)
    for _ in range(60):
        identity(graph(8, [e for e in combinations(range(8), 2)
                           if rng.random() < 0.32]))
    print("direct and matching optima agree")
