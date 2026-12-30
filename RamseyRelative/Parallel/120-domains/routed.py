"""Local identities for Routed.md. Assertions must be enabled."""
from itertools import combinations, product, permutations

if not __debug__:
    raise RuntimeError("Enable assertions")


def subsets(items):
    for k in range(len(items)+1):
        for ss in combinations(items, k):
            yield set(ss)


def check_network():
    # Two matched pairs, one common point, two ordinary demands.
    # Indices rather than host vertices are used for the paths.
    count = nontrivial = 0
    ids = {0, 1, 2}
    for cross in subsets([(0, 1), (1, 0)]):
        for bits in product(range(2), repeat=10):
            starts = [{i for i in ids if bits[5*d+i]} for d in range(2)]
            ends = [{i for i in ids if bits[5*d+(2 if i == 2 else i+3)]}
                    for d in range(2)]
            # Verify the rank premise by all choices from the matched pairs,
            # the common point and the independent demands.
            ok = True
            for s in [{0}, {1}, {0, 1}]:
                left = set.union(*(starts[d] for d in s))
                right = set.union(*(ends[d] for d in s))
                for a in subsets(ids-left):
                    if len(s)+len(a)+len(ids-right-a-{i for i, j in cross if j in a}) > 3:
                        ok = False
            if not ok:
                continue
            count += 1
            def options(d, e):
                return [{i} for i in starts[d] & ends[e]] + [
                    {i, j} for i, j in cross if i in starts[d] and j in ends[e]]
            def routes(order):
                return any(not a & b for a in options(0, order[0])
                           for b in options(1, order[1]))
            assert any(routes(order) for order in permutations(range(2)))
            nontrivial += not routes((0, 1))
    print("rank eligible", count, "require permutation", nontrivial)


def check_link():
    # The two arms meet at 0. Vary all remaining base signs and spoke signs.
    edges = [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5), (5, 6), (6, 0), (1, 5), (2, 4)]
    count = extra = 0
    for tail in product(range(2), repeat=4):
        old = (0, 0, 0)+tail
        for signs in product(range(2), repeat=len(edges)-2):
            bases = (1, 1)+signs
            if any(old[i] == old[j] == s for (i, j), s in zip(edges, bases)):
                continue
            arrows = {(i, j) if old[i] == s else (j, i)
                      for (i, j), s in zip(edges, bases) if old[i] != old[j]}
            f = {0}
            for _ in old:
                f |= {i for i, j in arrows if j in f}
            edit = {0, 1} | {k for k, (i, j) in enumerate(edges)
                             if old[i] == old[j] and i in f and j in f}
            new = [x ^ (i in f) for i, x in enumerate(old)]
            assert all(not new[i] == new[j] == (bases[k] ^ (k in edit))
                       for k, (i, j) in enumerate(edges))
            count += 1
            extra += len(edit) > 2
    print("split links", count, "extra reversals", extra)


if __name__ == "__main__":
    check_network()
    check_link()
