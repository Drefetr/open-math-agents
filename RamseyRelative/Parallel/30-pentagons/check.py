"""Direct finite verification of the site tables. Python 3.10+, no dependencies."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("enable assertions")


def pairs(word):
    return {tuple(int(i, 16) for i in edge) for edge in word.split()}


def independent(seq, edges):
    return all(not (i in seq and j in seq) for i, j in edges)


def triangle_free(vertices, edges):
    assert all(i in vertices and j in vertices and i < j for i, j in edges)
    return not any(all(e in edges for e in combinations(t, 2))
                   for t in combinations(sorted(vertices), 3))


def subsets(vertices):
    for k in range(len(vertices) + 1):
        for s in combinations(vertices, k):
            yield frozenset(s)


# Original order a,a',d,d',e,f,u,v. Each record gives the extra incidences
# of u,v with the four links, then the edges of the new graph (hex digits).
CASES = {
    "shore": ("", "03 08 12 18 25 35 49 4a 58 59 67 68 69 7a 8a"),
    "one":   ("06", "03 08 12 18 25 35 49 4a 58 59 67 68 69 7a 8a"),
    "both":  ("06 16", "03 08 12 18 25 35 49 4a 58 59 67 68 69 7a 8a"),
    "three": ("06 16 27", "03 04 09 13 27 2a 37 3a 47 59 5a 68 69 79 8a"),
    "mates": ("06 17", "03 07 08 12 15 19 2a 36 48 49 56 57 58 69 6a 79 7a 8a"),
    "match": ("26 17", "04 07 13 14 17 1a 23 27 59 5a 68 69 78 79 8a"),
    "mixed": ("06 27", "05 08 09 14 15 17 1a 23 24 37 3a 48 49 69 6a 78 79 8a"),
}


def rows(case, old):
    """Works on actual exterior points or on the set of incidence types."""
    a, b, c, d, s, f, u, v = old
    r = s | f
    if case in ("shore", "one", "both"):
        h, g, w = a | b, c | d, s & f
        r6 = s - w - (h - g)
        r8 = f - w - h - g
        return [a, b, c, d, r, r - g - r8, r6, r - r6, r8, u, v]
    if case == "three":
        return [a, b, c, set(), d, r, s, set(), f, u, v]
    if case == "mates":
        return [a, b, c, d, r, s - b, f - d, f - a, u, v, s & b]
    if case == "match":
        return [a, set(), b, c, d, r, s, set(), f, u, v]
    if case == "mixed":
        return [a, a - s - v - (c - f), b, c, c - f - u - (a - s),
                d, r, s - c, f - a, u, v]
    raise ValueError(case)


def check_templates():
    for case, (extra, edges) in CASES.items():
        original = pairs("03 12 46 57 67 " + extra)
        graph = pairs(edges)
        assert triangle_free(range(8), original)
        assert triangle_free(range(11), graph)
        # No neighbours at both ends of an old edge. Incidences 47,56
        # would give another connector. Treat the empty type too.
        types = [t for t in subsets(range(8))
                 if independent(t, original | pairs("47 56"))
                 and (not {4, 5} <= t or
                      (case in ("shore", "one", "both") and not t & {2, 3}))]
        old = [{t for t in types if j in t} for j in range(8)]
        new = rows(case, old)
        assert len(new) == 11
        assert all(new[i].isdisjoint(new[j]) for i, j in graph)
        assert all(any(row <= bound for bound in old + [old[4] | old[5]])
                   for row in new)

        def legal(q):
            if not independent(q, original):
                return False
            if not q & {4, 5}:
                return True  # inside K
            return q & {0, 1, 2, 3} not in ({0, 2}, {1, 3})

        counts = [0] * 12
        for sites in subsets(range(11)):
            if not independent(sites, graph):
                continue
            size = len(sites)
            counts[size] += 1
            covered = set().union(*(new[i] for i in sites))
            available = {i for i in range(8) if old[i] <= covered}
            # The surviving exterior set avoids every available old row.
            assert size <= 1 or any(legal(set(q))
                                    for q in combinations(available, size - 1)), (
                                        case, sites, available)
        last = max(i for i, n in enumerate(counts) if n)
        print(case, "types", len(types), "independent by size", *counts[:last + 1])


def check_link_patterns():
    # Relabel the shores, their indices, and the direction of the path.
    seen = set()
    for extra, _ in CASES.values():
        for flip in range(4):
            for reverse in range(2):
                seen.add(frozenset((w ^ flip, k ^ reverse) for w, k in pairs(extra)))
    link_sets = [t for t in subsets(range(4)) if independent(t, pairs("03 12"))]
    mixed = [{0, 2}, {1, 3}]
    covered = both_shores = 0
    for left in link_sets:
        for right in link_sets:
            if left & right or left in mixed or right in mixed:
                continue
            if len(left) == len(right) == 2:
                both_shores += 1  # neither can have a private hit
                continue
            incidence = {(i, 6) for i in left} | {(i, 7) for i in right}
            assert incidence in seen
            covered += 1
    assert covered == len(seen)
    print("labelled patterns without a double at a missing pair:",
          covered, "by tables,", both_shores, "by single-hit rule")


if __name__ == "__main__":
    check_templates()
    check_link_patterns()
