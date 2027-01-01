"""Direct finite checks for SimultaneousRoutes.md. Standard library only."""
from itertools import combinations, product
from random import Random


def subsets(a):
    a = sorted(a)
    return [frozenset(x) for j in range(len(a)+1) for x in combinations(a, j)]


def match(rows, slots):
    owner = {}

    def visit(i, seen):
        for s in rows[i] & slots:
            if s in seen:
                continue
            seen.add(s)
            if s not in owner or visit(owner[s], seen):
                owner[s] = i
                return True
        return False
    return sum(visit(i, set()) for i in range(len(rows)))


def union(a):
    return frozenset().union(*a)


def check(layers, fresh, rows, conflicts):
    # Disjoint slot names. A conflict is (layer, slots, fresh points).
    slots = union(layers)
    old = sum(rows, [])
    base = match(old, slots)
    ranks = []
    for s, rr in zip(layers, rows):
        ranks.append({x: len(x)+match(rr, s-x)-match(rr, s) for x in subsets(s)})
    cuts = subsets(fresh)
    low = len(fresh)
    count = 0
    for edges in product(*(list(product(u, v)) for _, u, v in conflicts)):
        count += 1
        adj = {y: frozenset(x for x, z in edges if y == z) for y in fresh}
        flow = match(old + list(adj.values()), slots) - base
        low = min(flow, low)
        bills = []
        for a in cuts:
            n = union(adj[y] for y in a)
            bills.append(len(fresh-a) + sum(r[n & s] for r, s in zip(ranks, layers)))
        assert flow == min(bills)

    def cost(x):
        size = max(len(a) for a in cuts if all(
            u & x[i] or not v <= a for i, u, v in conflicts))
        return len(fresh)-size + sum(r[y] for r, y in zip(ranks, x))

    assert low == min(cost(x) for x in product(*map(subsets, layers)))
    used = [frozenset() for _ in layers]
    rest = fresh
    chosen = []
    for i, u, v in conflicts:
        r, x = ranks[i], used[i]
        if v <= rest and all(r[x | {z}] > r[x] for z in u):
            chosen.append((i, u, v))
            used[i] |= u
            rest -= v
    closed = [frozenset(z for z in s if r[x | {z}] == r[x])
              for r, x, s in zip(ranks, used, layers)]
    assert low <= cost(closed) <= sum(len(u)+len(v) for _, u, v in chosen)
    for i, u, v in conflicts:
        r, x = ranks[i], used[i]
        assert not v <= rest or any(r[x | {z}] == r[x] for z in u)
    for edges in product(*(list(product(u, v)) for _, u, v in chosen)):
        assert len({y for _, y in edges}) == len(edges)
        assert match(old + [{x} for x, _ in edges], slots) == base + len(edges)
    return count


def cycle(n):
    # A private tip on each edge of a cycle. Check worst projection
    # and the physical packing independently.
    edges = [{i, (i+1) % n} for i in range(n)]
    worst = min(len(set(rep)) for rep in product(*edges))
    pack = max(len(a) for a in subsets(range(n))
               if len(union(edges[i] for i in a)) == 2*len(a))
    assert worst == (n+1)//2 and pack == n//2


if __name__ == "__main__":
    # Matching one old row into two slots makes either singleton
    # span both slots. The other fresh point must remain untouched.
    check([frozenset([0, 1])], frozenset([2, 3]), [[{0, 1}]],
          [(0, {0}, {2}), (0, {1}, {3})])
    # Repeated layer copies with a common fresh side. Multiple fresh
    # alternatives for each original slot, one per repetition.
    for h in range(2, 6):
        check([frozenset([i]) for i in range(h)], frozenset(range(h, 2*h)),
              [[] for _ in range(h)],
              [(i, {i}, {y}) for i in range(h) for y in range(h, 2*h)])
    rng = Random(151)
    total = 0
    for _ in range(100):
        layers = [frozenset(range(i, i+3)) for i in (0, 3)]
        fresh = frozenset(range(6, 10))
        rows = [[rng.choice(subsets(s)) for _ in range(rng.randrange(3))]
                for s in layers]
        conflicts = []
        for _ in range(6):
            i = rng.randrange(2)
            a, b = rng.choice([(1, 1), (1, 2), (2, 1)])
            conflicts.append((i, frozenset(rng.sample(sorted(layers[i]), a)),
                              frozenset(rng.sample(sorted(fresh), b))))
        total += check(layers, fresh, rows, conflicts)
    for n in range(4, 12):
        cycle(n)
    print("100 abstract crossing systems,", total, "projections, cycles 4..11 passed")
