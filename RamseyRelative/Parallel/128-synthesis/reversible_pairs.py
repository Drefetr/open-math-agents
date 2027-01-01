"""Small combinatorial regressions for ReversiblePairs, standard library."""
from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random

from record_splits import conflicts, pairs, rank, safe, subsets


def shattered_pair(words, length):
    for i, j in combinations(range(length), 2):
        seen = {(w[i], w[j]) for w in words}
        for a, b in product(list(combinations(range(3), 2)), repeat=2):
            if set(product(a, b)) <= seen:
                return True
    return False


def words():
    rng = Random(151)
    groups = defaultdict(set)
    boundary = defaultdict(set)
    for z in product(range(3), repeat=6):
        active = set(range(6)) - {rng.randrange(6)}
        deficit = rng.randrange(2)
        for indices in combinations(sorted(active), 4):
            groups[indices, deficit].add(tuple(z[i] for i in indices))
        winner = max(range(3), key=z.count)
        major = [i for i in range(6) if z[i] == winner]
        assert len(major) >= 2
        for i, j in combinations(major, 2):
            boundary[i, j].add((z[i], z[j]))
    best = max(groups.values(), key=len)
    assert len(best)*2*comb(6, 4) >= 3**4*comb(5, 4)
    assert len(best) > 1+3*4 and shattered_pair(best, 4)
    assert not any(shattered_pair(ws, 2) for ws in boundary.values())
    print("729 responses, largest common projection", len(best))


def blocks(m):
    v = set(range(6*m))
    g = {p for p in pairs(v) if len({x//6 for x in p}) == 1
         and len({x//2 for x in p}) == 2}
    return v, g


def switches():
    m = 4
    v, g = blocks(m)
    f = conflicts(v, g)
    corners = set(range(0, 6*m, 2))
    for z in product(range(3), repeat=m):
        deleted = {6*i+2*j for i, j in enumerate(z)}
        q = v - deleted - {x+1 for x in deleted}
        live = conflicts(v-deleted, g)
        assert len(q) == 4*m and safe(q, live) and safe(q, f)
        assert all(not safe(q | {x}, f) for x in v-q)
        for x in deleted:
            edge = {6*(x//6)+j for j in (0, 2, 4)} - {x}
            assert edge <= q and x+1 not in corners | q
            assert edge | {x+1} in live
    triangle = {0, 1, 2}
    assert not safe({1, 2}, conflicts({1, 2}, set(pairs(triangle))))
    print("81 simultaneous support patterns and bare-edge negative control")


def payments():
    v, g = blocks(1)
    f = conflicts(v, g)
    assert rank(v, f) == 4 and len(f) == 8
    rows = [s for s in subsets(v) if safe(s, f)]
    count = 0
    for q, a, b in product(rows, repeat=3):
        if q & a & b:
            continue
        cost = {x: 2-sum(x in s for s in (q, a, b)) for x in v}
        assert min(cost.values()) >= 0
        # Scale uniform vertex weights by 24. Each triangle gets one.
        assert all(sum(cost[x] for x in t) >= 2-len(q&t) for t in f)
        assert sum(2-len(q&t) for t in f) <= 4*sum(cost.values())
        common = v - (q | a | b)
        assert 2*len(common) <= sum(cost.values())
        count += 1
    print(count, "weighted multiplicity tests")


def grouping(edges, limit):
    # Triangle nodes are tuples, vertex nodes are integers.
    adj = {}
    for tri in edges:
        for x in tri:
            adj.setdefault(x, []).append(tri)
            adj.setdefault(tri, []).append(x)
    groups, seen = [], set()

    def visit(x):
        seen.add(x)
        rem = [x] if isinstance(x, tuple) else []
        for y in adj[x]:
            if y not in seen:
                rem.extend(visit(y))
                if isinstance(x, int) and len(rem) >= limit:
                    groups.append(rem)
                    rem = []
        if len(rem) >= limit:
            groups.append(rem)
            return []
        return rem

    for x in adj:
        if isinstance(x, int) and x not in seen:
            rest = visit(x)
            if rest:
                groups.append(rest)
    return groups


def check_groups():
    from fractions import Fraction
    rng = Random(151)
    count = 0
    for trial in range(60):
        # Each new triangle has its own fresh vertex, hence independent columns.
        mass = {}
        for i in range(2, 150):
            if trial % 3 == 0:
                a, b = 0, 1
            elif trial % 3 == 1:
                a, b = rng.sample(range(i), 2)
            else:
                a, b = i-2, i-1
            mass[a, b, i] = rng.randint(1, 90)
        for i in range(150, 180, 3):
            mass[i, i+1, i+2] = rng.randint(1, 90)
        for limit in (1, 2, 3, 7, 11):
            groups = grouping(mass, limit)
            flat = [t for g in groups for t in g]
            assert len(flat) == len(set(flat)) and set(flat) == set(mass)
            bills = []
            for g in groups:
                vertices = set().union(*g)
                assert len(vertices) <= 2*len(g)+1 <= 6*limit+1
                value = sum(mass[t] for t in g)
                bills.append((Fraction(value, len(vertices)), len(vertices), value, vertices))
            assert sum(x[1] for x in bills)*limit <= (2*limit+2)*180
            budget = rng.randrange(6*limit+2, 180)
            cost = gain = 0
            deleted = set()
            for _, size, value, vertices in sorted(bills, key=lambda x: -x[0]):
                if cost+size > budget:
                    break
                cost += size
                gain += value
                deleted.update(vertices)
            assert len(deleted) <= cost <= budget
            assert gain*(2*limit+2)*180 >= (budget-6*limit-1)*limit*sum(mass.values())
            count += 1
    print(count, "group and deletion tests")


if __name__ == "__main__":
    words()
    switches()
    payments()
    check_groups()
