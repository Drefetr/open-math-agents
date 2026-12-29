"""Small checks of Tests.md. The large live hosts are not instantiated."""
from itertools import combinations, product

if not __debug__:
    raise SystemExit('run without -O')


def rank(graph, allowed):
    if not allowed:
        return 0
    v = min(allowed)
    rest = allowed - {v}
    return max(rank(graph, rest), 1 + rank(graph, rest - graph[v]))


def make(n, edges):
    graph = [set() for _ in range(n)]
    for x, y in edges:
        graph[x].add(y)
        graph[y].add(x)
    return graph


def subsets(seq):
    for n in range(len(seq) + 1):
        for x in combinations(seq, n):
            yield set(x)


def local():
    # Vertices 4,5 play p,q. Test each locally possible row at cap four.
    v = set(range(6))
    grounds = list(subsets(v))
    graphs = rows = 0
    for edges in subsets(list(combinations(range(6), 2))):
        b = make(6, edges)
        if any(b[x] & b[y] for x, y in edges) or rank(b, v) > 4:
            continue
        graphs += 1
        for a in grounds:
            forced = {(x, y) for x, y in edges if x in a and y in a}
            if len(forced) > 2 or any(y >= 4 for x, y in forced):
                continue
            rows += 1
            predicted = rank(b, v - a) <= 3
            for part in subsets(forced):
                if not part:
                    continue
                ends = set().union(*part)
                if any(x in ends and y in ends for x, y in edges - part):
                    continue
                rest = v - ends - set().union(*(b[x] for x in ends))
                predicted &= rank(b, rest) <= 4 - len(ends)
            out = make(7, (edges - forced) | {(x, 6) for x in a})
            assert predicted == (rank(out, v | {6}) <= 4)
    print('six-point pair graphs and rows', graphs, rows)


def examples():
    for path in [3, 5]:
        edges = {(i, i+1) for i in range(path-1)}
        ends = [(0, 1), (path-2, path-1)]
        size = 5 if path == 3 else 6
        values = [rank(make(size, edges - d), set(range(size))) for d in subsets(ends)]
        assert values == [4, 4, 4, 5]
        print('path order and ranks', path, values)
    assert rank(make(5, []), set(range(5))) == 5
    assert rank(make(6, [(0, 2), (5, 0), (5, 1)]), set(range(6))) == 4
    print('mixed example passed')


def walk():
    checked = 0
    for chosen, free in product(subsets([1, 2, 3]), subsets([1, 2])):
        # First switch loses an endpoint if any row is selected.
        loss = int(bool(chosen))
        for j in [2, 3]:
            # w_j costs one point. A whole excluded shore cannot be used.
            losses = [int(bool(chosen - {j}))]
            if j not in chosen:
                losses.append(0)
            loss += min(losses)
        # The two free labels each pay their own charge.
        assert loss + len(free) >= len(chosen) + len(free)
        checked += 1
    print('Walk subsets with free labels', checked)


def rung():
    # Direct include/exclude on all 21 points, with the 0--1 rung erased.
    v = set(range(21))
    edges = {(i, j) for i, j in combinations(v, 2) if (i//3 - j//3) % 7 in (1, 6)}
    g = make(21, edges - {(0, 3)})
    full = rank(g, v)
    avoid = rank(g, v - {0, 3, 12})
    both = 2 + rank(g, v - {0, 3} - g[0] - g[3])
    assert (full, avoid, both) == (9, 8, 8)
    print('32 rung ranks, all, missing row, using both', full, avoid, both)


if __name__ == '__main__':
    local()
    examples()
    walk()
    rung()
