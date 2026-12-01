"""Verify the high-only crossing counts used in the interior R exclusion."""

from collections import Counter
from itertools import combinations


HIGHS = set(range(14))
R = set(range(10))
BOUNDARY = R - {0, 5}
OTHER = HIGHS - R
MATES = {10: 13, 13: 10, 11: 12, 12: 11}
OTHER_GROUPS = ({10, 13}, {11, 12})
OVERLAP_GROUPS = ({1, 4, 7, 8}, {2, 3, 6, 9})


def high_graph(mask):
    edges = [(0, v) for v in range(1, 5)]
    edges += [(5, v) for v in range(6, 10)]
    edges += [(v, v + 5) for v in range(1, 5)]
    edges += [(s, u) for u, support in enumerate(((1, 2), (1, 3), (2, 4), (3, 4)), 10)
              for s in support]
    optional = [(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5),
                (4, 7), (5, 6)]
    edges += [(u + 6, v + 6) for i, (u, v) in enumerate(optional) if mask & (1 << i)]
    graph = [set() for _ in HIGHS]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    return graph


def verify_boundary_cut(full):
    patterns = Counter(frozenset(full[p] & OTHER) for p in BOUNDARY)
    assert patterns == {frozenset((u, v)): 2 for u in OTHER_GROUPS[0] for v in OTHER_GROUPS[1]}
    allowed = {frozenset(pair) for group in OVERLAP_GROUPS for pair in combinations(group, 2)}
    for p in BOUNDARY:
        assert len(R & full[p]) == 2
        assert all(len(full[p] & full[u]) == 2 for u in OTHER - full[p])
        for q in BOUNDARY - {p} - full[p]:
            expected = 1 if frozenset((p, q)) in allowed else 2
            assert len(full[p] & full[q]) == expected
    for u in OTHER:
        marks = full[u] & BOUNDARY
        partners = set.union(*(full[p] - {u} for p in marks))
        assert marks | (partners & R) == R
        assert partners & OTHER == OTHER - {u, MATES[u]}


def verify_extra_low_appends(mask, full):
    bare = high_graph(mask)
    for u in OTHER:
        mate = MATES[u]
        # The original high support is four R and the bare mate. At F3 the
        # mate is nonbare and enters as the third independent ordinary extra.
        support = bare[u] | {mate}
        assert support == (full[u] & R) | {mate}
        assert len(support & R) == 4 and len(support) == 5
        assert all(not (bare[v] & support) for v in support)
        omitted = HIGHS - support - {u}
        assert len(omitted) == 8
        assert all(len(bare[v] & support) == 2 for v in omitted)


def main():
    full = high_graph(0x3ff)
    verify_boundary_cut(full)
    print("Boundary cut: four co-selection pairs and twelve possible low-list overlaps")
    for mask in (0x1ff, 0x2ff, 0x3ff):
        verify_extra_low_appends(mask, full)
        print(f"{mask:#x}: at each U append, eight unmarked highs receive exactly two crossings")


if __name__ == "__main__":
    main()
