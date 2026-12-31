"""Small exact checks of the exterior packing inequalities."""
from fractions import Fraction
from itertools import combinations, product


def edge(a, b):
    return frozenset((a, b))


def subsets(items):
    for k in range(len(items) + 1):
        for a in combinations(items, k):
            yield frozenset(a)


def fixture():
    # Two base paths. Outsiders use one disjoint edge of each as blockers.
    base = set(range(8))
    outside = {8, 9, 10}
    contacts = {8: (0, 2, 4, 6), 9: (0, 3, 5, 7), 10: (1, 2, 5, 6)}
    edges = {edge(a+i, a+j) for a in (0, 4) for i in (0, 1) for j in (2, 3)}
    edges -= {edge(1, 3), edge(4, 7)}
    edges.update(edge(x, y) for x, y in combinations(outside, 2))
    for x, row in contacts.items():
        edges.update(edge(x, u) for u in row)
    cliques = [s for s in subsets(base | outside)
               if all(edge(x, y) in edges for x, y in combinations(s, 2))]
    assert max(map(len, cliques)) == 3
    bad = [s for s in cliques if len(s) == 3 or
           (len(s) == 2 and not any(s < t for t in cliques))]
    assert not any(s <= base for s in bad)
    assert all(frozenset((x, a, b)) in bad for x, row in contacts.items()
               for a, b in (row[:2], row[2:]))
    assert frozenset(outside) in bad
    return {x: (row[0], row[2]) for x, row in contacts.items()}


def verify(lists, forbidden, used, strong):
    # Designate the last pair of different labels in each triangle assignment.
    vertices = tuple(lists)
    labels = set().union(*lists.values())
    records = []
    for assignment in product(*lists.values()):
        choices = [(edge(i, j), edge(x, y))
                   for (x, i), (y, j) in combinations(zip(vertices, assignment), 2)
                   if i != j]
        assert choices
        records.append(choices[-1])
    if any(f not in forbidden and (not used if strong else e not in used)
           for f, e in records):
        return 0
    a = 1 + max(sum(x in e for e in used) for x in vertices) if strong else 1
    colours = {}
    for i in labels:
        for x in vertices:
            if i not in lists[x]:
                continue
            blocked = {c for (j, y), c in colours.items()
                       if j == i and edge(x, y) in used} if strong else set()
            colours[i, x] = min(set(range(a))-blocked)
    W = sum(map(len, lists.values()))
    B = sum(len(list(combinations(row, 2))) for row in lists.values())
    L = max(sum(i in row for row in lists.values()) for i in labels)
    d = max(map(len, lists.values()))
    p = Fraction(2, 3)
    z = p/a
    mean = 0
    for state in product(range(-1, a), repeat=len(labels)):
        trial = dict(zip(sorted(labels), state))
        hits = {i for i in labels if trial[i] >= 0}
        prob = z**len(hits)*(1-p)**(len(labels)-len(hits))
        active = hits - set().union(*(f for f in forbidden if f <= hits))
        ass = {x: i for x in vertices for i in lists[x]
               if i in active and trial[i] == colours[i, x]}
        drop = set()
        for e in used:
            x, y = sorted(e)
            if e <= ass.keys():
                assert not strong or ass[x] != ass[y]
                if ass[x] != ass[y]:
                    drop.add(x)
        kept = set(ass)-drop
        assert len(kept) <= 2
        mean += prob*len(kept)
    assert z*W-z*z*(B+2*a*L*len(forbidden)+len(used)*d*d) <= mean
    return 1


if __name__ == "__main__":
    rows = fixture()
    pairs = [edge(i, j) for i, j in combinations(sorted(set().union(*rows.values())), 2)]
    middle = [edge(x, y) for x, y in combinations(rows, 2)]
    for strict in (False, True):
        cases = sum(verify(rows, f, e, strict)
                    for f in (set(), set(pairs), set(pairs[:3]), set(pairs[3:]))
                    for e in subsets(middle))
        assert cases > 0
        print("Full exterior edge exclusion", strict, "checked cases", cases)
