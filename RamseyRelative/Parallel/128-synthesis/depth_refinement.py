"""Local regressions for DepthRefinement.md. Python assertions must be enabled."""
from itertools import combinations, product
from boundary_gain import conflicts, points, subsets
from forced_shores import V, edges as module_edges, neighbours, independent, subsets as sets_of_size


def check_module():
    row = {8, 11}
    assert independent(row)
    link = [e for e in module_edges if e <= neighbours(0)]
    assert len(link) == 5 and [e for e in link if not e & row] == [{1, 5}]
    assert all(any(z and all(z in neighbours(v) for v in e) for z in V) for e in link)
    triangles = [t for t in sets_of_size(V, 3)
                 if all(e in module_edges for e in sets_of_size(t, 2))]
    tops = [t for t in sets_of_size(V-{0}, 6) if not any(s <= t for s in triangles)]
    missed = [t for t in tops if not t & row]
    assert missed and all({1, 5} <= t for t in missed)
    assert all(1 in t and 1 in u for t in missed for u in missed)
    print(len(tops), "surviving module tops,", len(missed), "missed locally")


def check_small():
    v = 15
    pairs = list(map(sum, combinations(points(v), 2)))
    one = groups = split = 0
    for mask in range(63):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        def indep(w):
            return not any(e & w == e for e in edges)
        banned = {w: conflicts(w, edges) for w in subsets(v)}
        safe = {w: [t for t in subsets(w) if not any(f & t == f for f in banned[w])]
                for w in subsets(v)}
        for old in subsets(v):
            if not indep(old):
                continue
            def score(t):
                return t.bit_count() - bool(t & old)
            limit = max(map(score, safe[v]))
            for fresh in subsets(v ^ old):
                if not indep(old | fresh):
                    continue
                for moved in subsets(old):
                    def gain(t):
                        return (bool(t & (fresh | moved)) + bool(t & (old ^ moved))
                                - bool(t & old))
                    assert all(gain(t) >= 0 for t in safe[v])
                    for y in subsets(v):
                        tight = [t for t in safe[v ^ y] if score(t) == limit]
                        passes = all(t & (fresh | moved) and
                                     (not t & old or t & (old ^ moved)) for t in tight)
                        assert passes == all(score(t)-gain(t) < limit for t in safe[v ^ y])
                        split += 1
            for x in subsets(v ^ old):
                if not x:
                    continue
                outside = v ^ x
                systems = [(x,)]
                if x.bit_count() == 2 and indep(x):
                    systems.append(tuple(points(x)))
                for pivots in systems:
                    for rows in product(list(subsets(outside ^ old)), repeat=len(pivots)):
                        if len(rows) == 2 and rows[0] & rows[1]:
                            continue
                        if not indep(old | sum(rows)):
                            continue
                        for y in subsets(outside):
                            left = outside ^ y
                            # A blocker union survives iff safe intrinsically
                            # and all points are still present.
                            def blocked(p, t):
                                return any(p & f and (f ^ p) & t == f ^ p for f in banned[v])
                            if any(all(blocked(p, t) for p in points(group))
                                   for group, row in zip(pivots, rows)
                                   for t in safe[left] if not row & t):
                                continue
                            assert all(score(t) - sum(bool(row & t) for row in rows)
                                       <= limit-len(rows) for t in safe[left])
                            if len(pivots) == 1:
                                one += 1
                            else:
                                groups += 1
    print(split, "split tests,", one, "one-group and", groups, "two-group certificates")


if __name__ == "__main__":
    check_module()
    check_small()
