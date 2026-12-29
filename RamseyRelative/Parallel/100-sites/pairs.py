"""An independent upper bound using degree budgets and only pair profiles.

Generate the W-to-group rows one body vertex at a time. For a surviving
tuple of groups, propagate mandatory and forbidden edges to contradiction.
No external data or solver. See README for the classification of bodies.
"""
from functools import reduce
from itertools import combinations, product
from operator import or_


def bodies():
    matching = [(0, 1), (2, 3), (4, 5)]
    for extra in [[], [(1, 2)], [(1, 2), (0, 3)], [(1, 2), (3, 4)], [(1, 2), (2, 4)]]:
        yield 6, matching + extra
    cycle = [(i, (i+1) % 5) for i in range(5)]
    yield 6, cycle
    yield 7, cycle + [(5, 6)]


def contradict(groups, sets):
    """One Boolean variable for each allowable intergroup edge."""
    vertices = range(4 * len(groups))
    rows = [{i for i, y in enumerate(g) if y >> a & 1}
            for g in groups for a in range(4)]
    var = {(u, v): 1 << b for b, (u, v) in enumerate(combinations(vertices, 2))
           if u//4 != v//4 and rows[u].isdisjoint(rows[v])}
    negative = [sum(var[e] for e in combinations(t, 2))
                for t in combinations(vertices, 3) if all(e in var for e in combinations(t, 2))]
    positive = set()
    for i, j in combinations(range(len(groups)), 2):
        for s in sets:
            free = [[u for u in range(4*k, 4*k+4) if rows[u].isdisjoint(s)] for k in (i, j)]
            # A six-set on s and two groups must contain an edge.
            for a in range(2, 5-len(s)):
                for p in combinations(free[0], a):
                    for q in combinations(free[1], 6-len(s)-a):
                        positive.add(sum(var.get(e, 0) for e in product(p, q)))

    yes = no = 0
    while True:
        old = yes, no
        for clause in positive:
            if clause & yes:
                continue
            left = clause & ~no
            if not left:
                return
            if left.bit_count() == 1:
                yes |= left
        for clause in negative:
            if clause & no:
                continue
            left = clause & ~yes
            if not left:
                return
            if left.bit_count() == 1:
                no |= left
        if (yes, no) == old:
            raise RuntimeError(f"propagation did not suffice for {groups}")


def analyse(w, edges):
    h = 10-w
    adj = [set() for _ in range(w)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    slack = [3-len(row) for row in adj]
    limit = sum(slack) - (h-1)*(w-4)
    sets = [s for k in range(4) for s in combinations(range(w), k)
            if not any(adj[u].intersection(s) for u in s)]

    def generate(rows, budget):
        i = len(rows)
        if i == w:
            yield tuple(rows)
            return
        for m in range(1, 16):
            extra = m.bit_count()-1
            if extra > min(budget, slack[i]):
                continue
            if any(rows[j] & m for j in adj[i] if j < i):
                continue
            # Within a group put the four incidence columns in reverse
            # lexicographic order, looking at the earliest W vertex first.
            if any((m >> a & 3) == 2 and all((y >> a & 3) in (0, 3) for y in rows)
                   for a in range(3)):
                continue
            if any(s and s[-1] == i and
                   reduce(or_, (rows[j] for j in s[:-1]), m).bit_count() < len(s) for s in sets):
                continue
            yield from generate(rows+[m], budget-extra)

    groups = sorted(generate([], limit))
    # List every available choice of at least two sites for each s in W.
    def free(g, s):
        forbidden = reduce(or_, (g[i] for i in s), 0)
        return [p for p in range(16) if p.bit_count() >= 2 and not p & forbidden]

    possible = [[free(g, s) for s in sets] for g in groups]
    cost = [[i.bit_count()-1 for i in g] for g in groups]

    def compatible(i, j):
        if any(x+y > z for x, y, z in zip(cost[i], cost[j], slack)):
            return False
        # All sites in j that can see at least one site of mask p in i.
        allow = [sum(1 << a for a in range(4)
                     if all(not (m & x and y >> a & 1) for x, y in zip(groups[i], groups[j])))
                 for m in (1, 2, 4, 8)]
        reach = [reduce(or_, (allow[a] for a in range(4) if p >> a & 1), 0)
                 for p in range(16)]
        for idx, s in enumerate(sets):
            for p in possible[i][idx]:
                for q in possible[j][idx]:
                    if p.bit_count()+q.bit_count()+len(s) >= 6 and not reach[p] & q:
                        return False
        return True

    later = [set() for _ in groups]
    for j in range(len(groups)):
        for i in range(j+1):
            if compatible(i, j):
                later[i].add(j)

    def extend(chosen, rem, avail):
        if len(chosen) == h:
            contradict(chosen, sets)
            return 1
        count = 0
        for i in avail:
            new = [x-y for x, y in zip(rem, cost[i])]
            if min(new) >= 0 and sum(new) >= (h-len(chosen)-1)*(w-4):
                count += extend(chosen+[groups[i]], new, avail & later[i])
        return count

    rejected = extend([], slack, set(range(len(groups))))
    print(w, len(groups), sum(map(len, later)), rejected, flush=True)
    return rejected


if __name__ == "__main__":
    print("w types pairs contradictions")
    counts = [analyse(w, e) for w, e in bodies()]
    if counts != [56, 49, 0, 2, 0, 0, 0]:
        raise RuntimeError(counts)
