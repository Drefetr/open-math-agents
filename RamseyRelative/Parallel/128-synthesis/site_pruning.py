"""Small structural checks for SitePruning, using only the standard library."""
from collections import Counter
from itertools import combinations, product

from coded_veto import subsets, switches


def site_test():
    # Four labels on a path. Each endpoint proposes a C5 neighbourhood.
    n = 5
    ns = [{(i+1) % n, (i-1) % n} for i in range(n)]
    edges = [(0, 1), (1, 2), (2, 3)]
    all_j = [j for j in subsets(n) if j]
    overloaded = pruned = 0
    for centres in product(range(n), repeat=4):
        proposed = [ns[i] for i in centres]
        lost = [set() for _ in centres]
        for x, y in edges:
            lost[y] |= proposed[x]
        kept = [a-b for a, b in zip(proposed, lost)]
        assert all(not kept[x] & kept[y] for x, y in edges)
        assert all(not ns[i] & row for row in kept for i in row)
        pruned += kept != proposed
        for a in ({0, 2}, {1, 3}, set(range(4))):
            z = Counter(v for x, y in edges if y in a for v in proposed[x])
            assert all(sum(v in lost[x] for x in a) <= z[v] for v in range(n))
            if any(4*z[v] > len(a) for v in range(n)):
                overloaded += 1
                continue
            for j in all_j:
                good = [x for x in a if 2*len(j-lost[x]) >= len(j)]
                assert 2*len(good) >= len(a)
                assert all(bool(j & kept[x]) == bool((j-lost[x]) & proposed[x])
                           for x in good)
    assert overloaded and pruned


def host():
    # Enumerate independent choices of internal vertices on one private path.
    path = {}
    for x, y in product(range(2), repeat=2):
        path[x, y] = max(a+b for a, b in product(range(2), repeat=2)
                         if not (x*a or a*b or b*y))
        assert path[x, y] == 1-x*y
    m, u = 5, 2
    levels = m*u
    cols = [{i, i+m} for i in range(m)]
    edges = [(i+k*m, (i+1) % m+k*m) for k in range(u) for i in range(m)]
    tree = switches(list(range(m)))
    paths = m*(levels-u)
    c = levels*(paths+m)+u
    pools = [t for t in subsets(levels) if all(not (x in t and y in t)
                                              for x, y in edges)]
    maxima = []
    for t in pools:
        best = 0
        for selected in subsets(m):
            level = len(selected)+sum(not (selected & a and selected & b)
                                      for a, b in tree)
            value = level+sum(path[i in selected, x in t]
                              for i in range(m) for x in range(levels)
                              if x not in cols[i])
            best = max(best, value)
        assert best == paths+m-1+any(t <= col for col in cols)
        d = c-len(t)-levels*best
        assert d >= 0
        if d < u:
            assert any(len(col-t) <= d for col in cols)
        if d == 0:
            maxima.append(t)
    assert maxima == cols
    assert all(min(len(t & col) for col in cols) == 0 for t in pools)


def packing():
    pairs = list(combinations(range(5), 2))
    for mask in subsets(len(pairs)):
        edges = [pairs[i] for i in mask]
        for q in (1, 2, 3):
            used = Counter()
            taken = []
            for x, y in edges:
                if max(used[x], used[y]) < q:
                    taken.append((x, y))
                    used.update([x, y])
            z = {x for x in used if used[x] == q}
            assert q*len(z) <= 2*len(taken)
            assert all(e in taken or z.intersection(e) for e in edges)
            ends = set()
            for x, y in taken:
                if not ends.intersection((x, y)):
                    ends.update((x, y))
            assert len(ends)*q >= len(taken)


if __name__ == "__main__":
    from neighbourhood_codes import peel
    site_test()
    host()
    packing()
    peel()
    print("Site pruning, path switch ranks, edge packing and frequency peeling passed.")
