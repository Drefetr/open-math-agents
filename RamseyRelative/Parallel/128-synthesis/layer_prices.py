"""Regression checks for LayerPrices.md. Run with assertions enabled."""
from functools import lru_cache
from itertools import combinations
from boundary_gain import points, subsets, conflicts
from inductive_returns import feasible


@lru_cache(None)
def internal(edges):
    return feasible(max(edges, default=0).bit_length(), edges)


def check(graph, root, vertices):
    bans = set(conflicts(vertices, graph))
    bare = graph & bans
    left = vertices ^ root
    for e in bare:
        if e & root:
            left &= ~e
    layers = [root]
    unseen = left
    while layers[-1]:
        reach = 0
        for e in graph:
            if e & layers[-1]:
                reach |= e
        layers.append(reach & unseen)
        unseen &= ~reach
    count = 0
    for keep in subsets(left):
        v = keep | root
        edges = {e for e in graph if e & v == e}
        cross = {e for e in edges - bare if any(
            e & a and e & b for a, b in zip(layers, layers[1:]))}
        local = True
        for i in range(1, len(layers)-1):
            part = layers[i] & v
            adj = (layers[i-1] | layers[i+1]) & v
            es, _, active, ok = internal(frozenset(e for e in edges if e & part == e))
            pins = sum(1 << j for j, e in enumerate(es)
                       if any(e | x in bans for x in points(adj)))
            local &= (pins & active) in ok
        # Independently try every allowed retained graph and compare conflicts.
        fixed = bare & edges
        free = list(edges - cross - fixed)
        direct = False
        for mask in subsets((1 << len(free))-1):
            out = fixed | {e for j, e in enumerate(free) if mask >> j & 1}
            assert not any(e & root for e in out)
            new = conflicts(v, out)
            if all(any(c & f == c for c in new) for f in bans if f & v == f):
                direct = True
                break
        assert direct == local
        count += 1
    return count


def example(m):
    root = 1
    graph, plus, minus, rows = set(), set(), set(), set()
    for i in range(m):
        a, b, c, *tips = [1 << (9*i+j) for j in range(1, 10)]
        rows.add(a | b | c)
        for u, v in [(a, b), (b, c), (c, a)]:
            w, t = tips.pop(), tips.pop()
            graph.update([root | w, root | t, w | t, w | u, w | v, t | u, u | v])
            plus.update([root | w, root | t, t | u])
            minus.add(w | t)
            rows.update([root | w | t, w | t | u, w | u | v])
    vertices = (1 << (9*m+1))-1
    assert set(conflicts(vertices, graph)) == rows
    assert not any(e & root for e in graph - plus)
    assert all(any(e & f == e for e in plus) == any(e & f == e for e in minus)
               for f in rows)
    # All three internal edges in each triangle pinned. Test every omission
    # in one copy, then use disjointness outside the required root.
    for i in range(m):
        layer = 14 << (9*i)
        tips = 1008 << (9*i)
        def works(x):
            if x & layer:
                return True
            return any(not any(e | w in rows for w in points(tips & ~x))
                       for e in map(sum, combinations(points(layer), 2)))
        assert min(x.bit_count() for x in subsets(layer | tips) if works(x)) == 1


if __name__ == "__main__":
    v = 31
    pairs = list(map(sum, combinations(points(v), 2)))
    total = 0
    for mask in subsets((1 << len(pairs))-1):
        graph = {e for j, e in enumerate(pairs) if mask >> j & 1}
        if any(sum(e & x == e for e in graph) == 6 for x in (v ^ p for p in points(v))):
            continue
        total += sum(check(graph, r, v) for r in points(v))
    print(total, "rooted five-point omission tests passed")
    for m in (1, 2, 4):
        example(m)
    print("crossing sign examples passed")
