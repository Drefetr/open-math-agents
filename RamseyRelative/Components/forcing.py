"""Local projection controls for forced outside supports. Python 3.10+.

The path, binary trees and balanced bulk are finite combinatorial tests.
No sampled graph here is claimed to realize the whole signed host or its
safe cap. The selected trace lists are supplied directly as projections.
"""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Bipartite.example_host import local


def tree(labels):
    """Return the two leaf sets below every internal split."""
    if len(labels) == 1:
        return []
    mid = len(labels)//2
    left, right = labels[:mid], labels[mid:]
    return [(frozenset(left), frozenset(right)), *tree(left), *tree(right)]


def split_cost():
    tested = singleton = 0
    for t in range(1, 15):
        labels = tuple(range(t))
        slots = tree(labels)
        assert len(slots) == t - 1
        for k in range(t+1):
            for selection in combinations(labels, k):
                chosen = set(selection)
                # Each slot is a bare pair. It is lost precisely when both
                # endpoints see chosen targets, one in each child subtree.
                blocked = sum(bool(chosen & l) and bool(chosen & r)
                              for l, r in slots)
                assert blocked == max(0, k-1)
                assert k + len(slots) - blocked == t - (k == 0)
                tested += 1
                if k == 1:
                    assert all(not (chosen & l) or not (chosen & r)
                               for l, r in slots)
                    singleton += 1
    print('Split sizes 1..14, target subsets, singleton cases', tested, singleton)


def paths():
    pairs = assignments = 0
    for s in range(2, 8):
        size = 2*s
        extensions = [(i, j) for i, j in combinations(range(size), 2)
                      if j-i > 1 and (j-i)%2 == 1]
        pairs += len(extensions)
        # A projected singleton for each path vertex forces its inclusion.
        allowed = []
        for bits in product(range(2), repeat=size):
            if all(bits[i] != bits[i+1] for i in range(size-1)):
                allowed.append(bits)
        assert len(allowed) == 2
        for i, j in extensions:
            assert (j-i+2)%2 == 1 and j-i+2 >= 5
            for bits, colour in product(allowed, range(2)):
                assert bits[i] == colour or bits[j] == colour
                assignments += 1
    print('Path half-sizes 2..7, forbidden neighbour pairs, rejected extensions',
          pairs, assignments)


def balanced(n, s):
    """Toy joint supports. The signs share these test data by design."""
    assert s >= 3 and n >= 5
    path = list(range(2*s))
    bulk = [list(range(2*s+j*n, 2*s+(j+1)*n)) for j in range(2)]
    # Within each bulk class, designate distinct labels for the four link
    # vertices. The remaining labels have no anchor attachment.
    spokes = [set(pair) for pair in zip(*bulk)][:4]
    edges = list(zip(path, path[1:]))
    edges += [(x,y) for i,x in enumerate(bulk[0])
              for j,y in enumerate(bulk[1]) if i != j]
    first = 2*s+2*n
    projections = {x: {x} for x in path}
    forbidden = {}
    for leaves in bulk:
        slots = []
        for left, right in tree(leaves):
            pair = first, first+1
            first += 2
            edges.append(pair)
            slots.append(pair)
            for u, targets, pin in zip(pair, (left, right), ((0,3),(1,4))):
                forbidden[u] = pin
                edges.extend((u, x) for x in (*targets,*pin))
        edge_set = set(edges)
        for q in leaves:
            # One available endpoint of every slot is enough. Only q can
            # be selected in a bipartite transversal containing the path.
            projections[q] = {q} | {next(u for u in pair
                                          if (u,q) not in edge_set)
                                     for pair in slots}
            assert len(projections[q]) == n

    neighbours = [set() for _ in range(first)]
    for x, y in edges:
        assert x != y and y not in neighbours[x]
        neighbours[x].add(y)
        neighbours[y].add(x)
    assert all(not neighbours[x] & neighbours[y] for x,y in edges)

    def independent(points):
        return all(neighbours[x].isdisjoint(points) for x in points)

    assert all(independent(I) for I in projections.values())
    flips = 0
    for sign, shore in product(range(2), repeat=2):
        anchors = spokes[2*shore] | spokes[2*shore+1]
        live = [set(part)-anchors for part in bulk]
        assert all(len(part) == n-2 for part in live)
        forced = set(path).union(*live)
        outside = set(range(first))-anchors
        assert outside-forced == set(forbidden)
        lists = [projections[x] for x in forced]
        assert all(project <= outside for project in lists)
        assert all(projections[x] & forced == {x} for x in forced)
        assert all({x} in lists for x in path)
        # Both components are connected, so the two orientations of each
        # are all the proper colourings of this forced bipartite support.
        for part in (set(path), set.union(*live)):
            seen = {min(part)}
            while True:
                more = set.union(*(neighbours[x] for x in seen)) & part
                if more <= seen:
                    break
                seen |= more
            assert seen == part
        for p, j in product(range(2), repeat=2):
            Y = set(path[p::2]) | live[j]
            V = set(path[1-p::2]) | live[1-j]
            assert not Y & V and Y | V == forced
            assert independent(Y) and independent(V)
            assert all(project & (Y|V) for project in lists)
            assert all(neighbours[x] & Y and neighbours[x] & V
                       for x in forbidden)
            b = n+s
            assert len(V) == len(Y) == b-2
            # Any possible U union W lies in the complement of V. The
            # whole complement already misses this outside lower trace.
            free = set(range(first))-V
            assert any(not trace & free for trace in (Y,V)
                       if trace <= outside and independent(trace) and len(trace)==b-2)
            flips += 1
    return flips


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    counts = local()
    assert counts == [2, 64]
    print('Original core states at losses zero and one', *counts)
    paths()
    split_cost()
    print('Two signs, two shores, all flips blocked, n=5..10, s=3..6',
          sum(balanced(n,s) for n,s in product(range(5,11),range(3,7))))
