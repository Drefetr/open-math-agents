"""Small physical check of the common packing argument, without order assumptions."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction


def assign(rows, cap):
    match = {}

    def augment(x, seen):
        for slot in product(sorted(rows[x]), range(cap)):
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in match or augment(match[slot], seen):
                match[slot] = x
                return True
        return False

    for x in sorted(rows):
        assert augment(x, set())
    return {x: i for (i, _), x in match.items()}


def main():
    # Two banks of exterior points. Each cross edge has at most one
    # private tip. Owner options belong to disjoint sets on the two banks.
    p = set(range(8))
    left, right = list(range(8, 40)), list(range(40, 72))
    rows = {x: {x % 3, (x+1) % 3} for x in left}
    rows.update({x: {3+x % 3, 3+(x+1) % 3} for x in right})
    records = []
    for x, y in product(left, right):
        r = {x, y}
        if (x+y) % 32 == 0:
            z = 72+len(rows)-64
            rows[z] = {6, 7}
            r.add(z)
        records.append(frozenset(r))
    own = assign(rows, 16)
    loads = Counter(own.values())
    assert set(own) == set(rows) and max(loads.values()) <= 16
    graph = {x: set() for x in p | set(rows)}
    for r in records + [frozenset((x, i)) for x in rows for i in rows[x]]:
        for x, y in combinations(r, 2):
            graph[x].add(y)
            graph[y].add(x)
    for x in graph:
        for y in graph[x]:
            for z in graph[x] & graph[y]:
                assert not graph[x] & graph[y] & graph[z]
    for r in records:
        for x, y in combinations(r, 2):
            assert graph[x] & graph[y] == r-{x, y}
    cuts = [set(A) for j in range(1, len(p)) for A in combinations(sorted(p), j)
            if 24 <= sum(loads[i] for i in A) <= 72]
    def crosses(pair, cut):
        x, y = pair
        return (own[x] in cut) != (own[y] in cut)

    weights = [Fraction(1)]*len(cuts)
    reserved = {8, 41, 73}
    used = set(reserved)
    chosen = []
    for step in range(20):
        score = {(i, j): sum(w for A, w in zip(cuts, weights) if (i in A) != (j in A))
                 for i, j in product(p, repeat=2)}
        options = [(score[own[x], own[y]], len(r), (x, y), r)
                   for r in records if not used & r for x, y in combinations(sorted(r), 2)]
        best, _, pair, record = max(options)
        before = sum(weights)
        assert best >= before/4
        weights = [w/2 if crosses(pair, A) else w for A, w in zip(cuts, weights)]
        assert sum(weights) == before-best/2
        chosen.append((pair, record))
        used.update(record)
    assert len(used-reserved) == sum(len(r) for _, r in chosen)
    assert {len(r) for _, r in chosen} == {2, 3}
    hits = [sum(crosses(pair, A) for pair, _ in chosen) for A in cuts]
    assert min(hits) > 0
    assert weights == [Fraction(1, 2**v) for v in hits]
    print("cuts, packed cliques, minimum crossings, triangles:",
          len(cuts), len(chosen), min(hits), sum(len(r) == 3 for _, r in chosen))


if __name__ == "__main__":
    main()
