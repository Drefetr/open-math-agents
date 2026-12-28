"""Finite checks for the strengthened one-release construction. Python 3.10+."""
from itertools import combinations, product
from referee import neighbours, pair, subsets, triangles


def block(path):
    # Anchor vertices 0,1. Potential nonconsecutive path triggers 2,3.
    slots = [(4, 5), (6, 7)] if path else [(4,), (5,)]
    base = set().union(*slots)
    cycles = [list(range(8, 13)), list(range(13, 18))]
    decoys = set().union(*cycles)
    edges, penalties = set(), []

    def join(x, y):
        assert x != y and pair(x, y) not in edges
        edges.add(pair(x, y))

    def penalty(x, y, anchor):
        left = 18 + 2*len(penalties)
        right = left + 1
        penalties.append((left, right))
        for a, b in [(left, right), (left, x), (right, y), (left, anchor), (right, 1-anchor)]:
            join(a, b)

    for slot, cycle in zip(slots, cycles):
        if path:
            join(*slot)
        for i, point in enumerate(slot):
            join(i, point)
            if path:
                join(2+i, point)
            for d in cycle:
                penalty(point, d, 1-i)
        for i, point in enumerate(cycle):
            join(cycle[i-1], point)
    for x, y in combinations(sorted(decoys), 2):
        if (x, y) not in edges:
            penalty(x, y, 0)

    vertices = set().union(*edges)
    adj = neighbours(vertices, edges)
    assert not triangles(vertices, edges)
    anchors = adj[0] | adj[1]
    assert anchors == base | set().union(*penalties) and not adj[0] & adj[1]
    for cycle in cycles:
        assert not any(all(col[i-1] != col[i] for i in range(len(cycle)))
                       for col in product((0, 1), repeat=len(cycle)))
    budget = len(slots) + len(penalties)
    assert budget == (57 if path else 47)
    # Once an independent subset off the penalty pairs is fixed,
    # the remaining choices within the disjoint pairs are independent.
    highest = [-1]*3
    possible = []
    for used in subsets(base | decoys):
        forbidden = set().union(*(adj[x] for x in used))
        if forbidden & used:
            continue
        available = [set(e) - forbidden for e in penalties]
        total = len(used) + sum(bool(opts) for opts in available)
        occupied = len(used & base)
        highest[occupied] = max(highest[occupied], total)
        if total == budget and len(used & decoys) <= 1:
            mandatory = (used & base).union(*(opts for opts in available if len(opts) == 1))
            possible.append((used & decoys, mandatory, forbidden))
    assert highest == [budget-1, budget, budget]
    avoided = replaced = 0
    for active in ([set(), {2}, {3}] if path else [set()]):
        options = [(p, must) for p, must, bad in possible if not bad & active]
        assert any(not p for p, _ in options)
        for release in anchors:
            if any(not p and release not in must for p, must in options):
                avoided += 1
                continue
            singletons = set().union(*(p for p, must in options if release not in must))
            assert any(set(cycle) <= singletons for cycle in cycles)
            replaced += 1
    if path:
        assert all(bad & {2, 3} for _, _, bad in possible)
    assert avoided + replaced == len(anchors)*(3 if path else 1)
    print('Path block' if path else 'Leaf block',
          'maxima at 0,1,2 slots occupied', highest, 'avoided, replaced', avoided, replaced)


def designations():
    sides = ({0, 1}, {2, 3})
    pairs = [{i, j} for i, j in product(*sides)]
    checked = 0
    for old in sides:
        for hits in subsets(range(4)):
            if len(hits & old) <= 1 and all(hits & p for p in pairs):
                assert set(range(4))-old <= hits
                checked += 1
    print('Admissible designated hitting sets across two shores', checked)


def upper_tests():
    edges = [set(e) for e in 'xy yz xv zv yt uv vw wt tu'.split()]
    counts = [0]*5
    for S in subsets('xyzuvwt'):
        if any(e <= S for e in edges):
            continue
        counts[len(S)] += 1
        if len(S) == 2 and not S & set('uwt'):
            assert S in (set('xz'), set('yv'))
        if len(S) == 3:
            assert S & set('uwt')
        if len(S) == 4:
            assert S == set('xzuw')
    print('Independent site sets by size', counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    block(False)
    block(True)
    designations()
    upper_tests()
