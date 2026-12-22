"""Local covering bounds in the neighbourhood of a pure vertex of degree eleven."""
from collections import defaultdict
from functools import cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions for this check")


# For each z, pairs (first p, result) in increasing order. Blank prefixes
# are impossible. Only the last field is an upper bound.
TABLE = (
    ((0, (0, 0, 0, 0)),),
    ((1, (0, 2, 1, 1)),),
    ((1, (0, 4, 2, 2)),),
    ((1, (1, 6, 5, 3)), (3, (0, 6, 5, 3))),
    ((1, (2, 8, 8, 4)),),
    ((1, (5, 10, 15, 5)), (3, (4, 10, 15, 5))),
    ((3, (6, 20, 24, 4)), (5, (6, 20, 24, 5))),
    ((3, (12, 28, 36, 2)), (4, (11, 28, 36, 4)),
     (5, (11, 28, 36, 5)), (9, (11, 28, 36, 6))),
    ((4, (16, 36, 50, 0)),),
)


def bounds(z, p):
    """Return (conflicts, debit, degree, single) or None for impossible."""
    assert 0 <= z <= 8 and 0 <= p <= 11
    return next((row for start, row in reversed(TABLE[z]) if start <= p), None)


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def extensions(graph):
    n = len(graph)
    vertices = range(n)
    triangles = [sum(1 << v for v in (i, j, k))
                 for i, j, k in combinations(vertices, 3)
                 if graph[i] >> j & graph[i] >> k & graph[j] >> k & 1]
    misses = [(1 << i) | (1 << j) for i, j in combinations(vertices, 2)
              if not graph[i] >> j & 1]
    for mask in range(1 << n):
        if any(mask & t == t for t in triangles) or any(not mask & pair for pair in misses):
            continue
        yield tuple(g | ((mask >> i & 1) << n) for i, g in enumerate(graph)) + (mask,)


def isomorphic(left, right):
    n = len(left)
    def search(mapping, unused):
        i = len(mapping)
        if i == n:
            return True
        for j in sorted(unused):
            if left[i].bit_count() != right[j].bit_count():
                continue
            if all((left[i] >> u & 1) == (right[j] >> v & 1) for u, v in enumerate(mapping)):
                if search(mapping + (j,), unused - {j}):
                    return True
        return False
    return search((), set(range(n)))


def graphs(previous):
    bins = defaultdict(list)
    for parent in previous:
        for graph in extensions(parent):
            signature = tuple(sorted(g.bit_count() for g in graph))
            if not any(isomorphic(graph, other) for other in bins[signature]):
                bins[signature].append(graph)
    return [g for group in bins.values() for g in group]


def price(graph):
    """Rows over bare-edge choices and the number of available anchors."""
    n = len(graph)
    vertices = range(n)
    edges = [((1 << i) | (1 << j), bool(graph[i] & graph[j]))
             for i, j in combinations(vertices, 2) if graph[i] >> j & 1]
    def inside(mask):
        return sum(1 << j for j, (pair, _) in enumerate(edges) if mask & pair == pair)
    exposed = sum(1 << j for j, (_, marked) in enumerate(edges) if not marked)
    triples = {inside(sum(1 << i for i in triple)) for triple in combinations(vertices, 3)}
    assert 0 not in triples
    obligations = [e for e in triples if e.bit_count() < 3]
    # Two forced marked neighbours can share one anchor. Three cannot.
    many = sum(sum(pair >> i & 1 and marked and (1 << j) in triples
                   for j, (pair, marked) in enumerate(edges)) >= 3 for i in vertices)
    masks = [(mask, inside(mask)) for mask in range(1, 1 << n)
             if all((graph[i] & graph[j] & mask) == 0 for i, j in combinations(vertices, 2)
                    if mask >> i & mask >> j & graph[i] >> j & 1)]
    for bare in subsets(exposed):
        options = [(mask, e) for mask, e in masks if not e & bare]
        # A demand is the bit set of anchor options which meet it.
        demands = [sum(1 << j for j, (m, _) in enumerate(options) if m >> i & 1)
                   for i in vertices]
        demands += [sum(1 << j for j, (_, e) in enumerate(options) if e & needs)
                    for needs in obligations if not needs & bare]
        if 0 in demands:
            continue
        kept = []
        for demand in sorted(set(demands), key=int.bit_count):
            if not any(demand & other == other for other in kept):
                kept.append(demand)
        moves = [[] for _ in kept]
        for j, (mask, e) in enumerate(options):
            hit = sum(1 << k for k, demand in enumerate(kept) if demand >> j & 1)
            for k, demand in enumerate(kept):
                if demand >> j & 1:
                    moves[k].append((hit, mask.bit_count(), e.bit_count()))
        moves = [sorted(set(group)) for group in moves]

        @cache
        def best(todo):
            """Minimise contacts and edge charges separately for all p."""
            if not todo:
                return [(0, 0)] * 12
            ans = [(999, 999)] * 12
            for hit, size, pairs in moves[(todo & -todo).bit_length() - 1]:
                child = best(todo & ~hit)
                for p in range(1, 12):
                    a, b = ans[p]
                    c, d = child[p-1]
                    ans[p] = (min(a, c + size), min(b, d + pairs))
            return ans

        for p, (cost, conflicts) in enumerate(best((1 << len(kept)) - 1)):
            if cost == 999:
                continue
            extra = (cost - n + p - 2) // (p - 1) if p > 1 else 0
            yield p, (bare.bit_count() + conflicts, bare.bit_count() + 2 * cost,
                      2 * len(edges) + cost, n - max(many, extra))
        best.cache_clear()


def audit_eight(graph):
    """Independently assign required zero edges to witnesses at order eight."""
    vertices = range(8)
    edges = {(i, j) for i, j in combinations(vertices, 2) if graph[i] >> j & 1}
    assert all(graph[i] & graph[j] for i, j in edges)
    triples = [edges.intersection(combinations(t, 2)) for t in combinations(vertices, 3)]
    needs = [q for q in triples if len(q) < 3]
    forced = set().union(*(q for q in needs if len(q) == 1))
    assert all(sum(i in edge for edge in forced) >= 3 for i in vertices)

    blocks = []
    for size in range(2, 9):
        for block in combinations(vertices, size):
            sub = edges.intersection(combinations(block, 2))
            if not any(q <= sub for q in triples if len(q) == 3):
                assert len(sub) <= size <= 5
                blocks.append((sub, size))

    # Forget the vertex-incidence demands and retain only conflict edges.
    # Enumerate their possible unions, including nonminimal ones.
    spare = sorted(edges - forced)
    for k in range(len(spare) + 1):
        for extra in combinations(spare, k):
            paid = forced.union(extra)
            if any(q.isdisjoint(paid) for q in needs):
                continue
            assert len(paid) >= 16
            if len(paid) >= 18:
                continue
            # A triangle-free set of at most 5 vertices here has at most
            # its order in edges, so a cost <= 17 has <= 1 unit to spare.
            choices = [(sub & paid, size) for sub, size in blocks if len(sub & paid) >= size - 1]

            def affordable(todo, left):
                if not todo:
                    return left >= 0
                if left < len(todo):
                    return False
                pivot = min(todo)
                return any(affordable(todo - cover, left - cost)
                           for cover, cost in choices if pivot in cover)
            assert not affordable(paid, 17)


def check():
    layer = [()]
    for z, expected in enumerate((1, 1, 2, 3, 6, 9, 15, 9, 3, 0)):
        assert len(layer) == expected
        if not layer:
            break
        results = defaultdict(list)
        for graph in layer:
            if z == 8:
                audit_eight(graph)
            for p, row in price(graph):
                results[p].append(row)
        for p in range(12):
            values = list(zip(*results[p]))
            got = None
            if values:
                got = tuple(min(c) for c in values[:3]) + (max(values[3]),)
            assert got == bounds(z, p), (z, p, got)
        print(f"z={z} classes={len(layer)} bounds={TABLE[z]}")
        layer = graphs(layer)
    print("No nine-zero graph. All 108 bounds verified.")


if __name__ == "__main__":
    check()
