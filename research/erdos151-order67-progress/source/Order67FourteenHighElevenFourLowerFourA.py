"""Necessary high-graph census for four A, all A terminals selecting four T.

Bare edges between lower-degree highs are initially omitted. Giving each
lower-degree high bare degree eight makes the terminal tests weaker.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from json import dumps


A = tuple(range(4))
D = tuple(range(4, 10))
W = tuple(range(10, 14))
D_FIRST = D[:4]
D_LAST = D[4:]
ALL = (1 << 14) - 1


def mask(xs):
    return sum(1 << x for x in xs)


AM = mask(A)
DM = mask(D)
WM = mask(W)


def vertex_ids(bitset):
    while bitset:
        bit = bitset & -bitset
        yield bit.bit_length() - 1
        bitset ^= bit


def add_edges(neighbors, edges):
    result = list(neighbors)
    for x, y in edges:
        if result[x] & result[y]:
            return None
        result[x] |= 1 << y
        result[y] |= 1 << x
    return result


A_PAIRS = [mask(xs) for xs in combinations(A, 2)]
D_QUADS = [mask(xs) for xs in combinations(D, 4)]


def a_supports(neighbors, degree_three):
    result = []
    has_probe = 0
    for a_pair in A_PAIRS:
        pair = list(vertex_ids(a_pair))
        if neighbors[pair[0]] & a_pair:
            continue
        forbidden = neighbors[pair[0]] | neighbors[pair[1]]
        for chosen_d in D_QUADS:
            if chosen_d & forbidden or chosen_d & ~degree_three:
                continue
            if any(neighbors[d] & chosen_d for d in vertex_ids(chosen_d)):
                continue
            support = a_pair | chosen_d
            if any((neighbors[q] & support).bit_count() != 2
                   for q in vertex_ids(ALL ^ support)):
                continue
            result.append(support)
            has_probe |= AM ^ a_pair
    return result if has_probe == AM else []


def t_options(neighbors, high_degrees, t):
    old_highs = neighbors[t]
    options = []
    outsiders = ALL ^ (old_highs | (1 << t))
    for vertex in vertex_ids(old_highs):
        outsiders &= ~neighbors[vertex]
    for extra in combinations(vertex_ids(outsiders), 4):
        extra_mask = mask(extra)
        if any(neighbors[x] & extra_mask for x in extra):
            continue
        chosen = old_highs | extra_mask
        omitted = ALL ^ (chosen | (1 << t))
        crosses = [(neighbors[q] & chosen).bit_count() for q in vertex_ids(omitted)]
        b = 83 - (chosen & WM).bit_count()
        excess = 5 + sum(max(0, crossing - 2) for crossing in crosses)
        if b - excess < 74:
            continue
        deficit = sum(high_degrees[q] - (1 if q in W else 2)
                      for q in vertex_ids(chosen))
        shortage = sum(max(0, 2 - crossing) for crossing in crosses)
        if 79 - deficit - shortage >= 74:
            options.append(chosen)
    return options


def w_matrices(column_sums):
    rows = list(combinations(D_FIRST, 2))
    for indices in combinations_with_replacement(range(len(rows)), 4):
        counts = Counter(q for i in indices for q in rows[i])
        if tuple(counts[q] for q in D_FIRST) == column_sums:
            yield [(q, w) for i, w in zip(indices, W) for q in rows[i]]


MATRICES = {column_sums: list(w_matrices(column_sums))
            for column_sums in product(range(4), repeat=4) if sum(column_sums) == 8}


def high_graphs():
    a_pairs = list(product(A[:2], A[2:]))
    for bits in range(16):
        a_edges = [edge for i, edge in enumerate(a_pairs) if bits & (1 << i)]
        an = add_edges([0] * 14, a_edges)
        choices = [list(combinations(D_LAST if a in A[:2] else D_FIRST,
                                     2 - an[a].bit_count()))
                   for a in A]
        for parents in product(*choices):
            adn = add_edges(an, [(a, d) for a in A for d in parents[a]])
            if adn is None:
                continue
            groups = [list(combinations(D_FIRST, 2 - adn[d].bit_count()))
                      for d in D_LAST]
            for crossings in product(*groups):
                dn = add_edges(adn, [(d, q) for d, group in zip(D_LAST, crossings) for q in group])
                if dn is None:
                    continue
                columns = tuple(3 - dn[d].bit_count() for d in D_FIRST)
                if columns not in MATRICES:
                    continue
                for middle_edge in ([], [tuple(D_LAST)]):
                    base = add_edges(dn, middle_edge)
                    if base is None:
                        continue
                    for w_edges in MATRICES[columns]:
                        wn = add_edges(base, w_edges)
                        if wn is None:
                            continue
                        allowed = [[w for w in W if not wn[d] & wn[w]] for d in D_LAST]
                        bsets = [[combs for size in range(len(pool) + 1)
                                  for combs in combinations(pool, size)
                                  if wn[d].bit_count() + size >= 3]
                                 for d, pool in zip(D_LAST, allowed)]
                        for extras in product(*bsets):
                            lower = add_edges(wn, [(d, w) for d, group in zip(D_LAST, extras) for w in group])
                            if lower is None:
                                continue
                            if any(lower[x] & lower[y] for x in range(14)
                                   for y in vertex_ids(lower[x] & ~((1 << (x + 1)) - 1))):
                                continue
                            yield len(a_edges), lower


def main():
    raw = Counter()
    possible_a = Counter()
    possible_t = Counter()
    for count, neighbors in high_graphs():
        raw[count] += 1
        high_degrees = [n.bit_count() for n in neighbors]
        degree_three = mask(d for d in D if high_degrees[d] == 3)
        probes = a_supports(neighbors, degree_three)
        if not probes:
            continue
        possible_a[count] += 1
        t_probes = {}
        for t in vertex_ids(degree_three):
            if (neighbors[t] & WM).bit_count() >= 2:
                t_probes[t] = t_options(neighbors, high_degrees, t)
        if not all(t_probes.values()):
            continue
        possible_t[count] += 1
        if count == 4:
            verify_double_star(neighbors, t_probes)
    if raw != {0: 28350, 1: 194400, 2: 342072, 3: 38208, 4: 798}:
        raise RuntimeError("Initial high graph counts changed")
    if possible_a != {0: 30, 1: 192, 2: 624, 4: 798}:
        raise RuntimeError("A probe counts changed")
    if possible_t != {0: 6, 4: 6}:
        raise RuntimeError("T probe counts changed")
    counts = dict(raw=raw, possible_a=possible_a, possible_t=possible_t)
    print(dumps(counts, sort_keys=True))


def verify_double_star(neighbors, t_probes):
    centers = [d for d in D if not neighbors[d] & WM]
    assert len(centers) == 2
    left, right = centers
    left_leaves = neighbors[left] & DM & ~(1 << right)
    right_leaves = neighbors[right] & DM & ~(1 << left)
    assert neighbors[left] == left_leaves | (1 << right)
    assert neighbors[right] == right_leaves | (1 << left)
    assert left_leaves.bit_count() == right_leaves.bit_count() == 2
    assert not left_leaves & right_leaves
    assert set(t_probes) == set(vertex_ids(left_leaves | right_leaves))

    w_by_side = []
    for center, own_leaves, opposite_leaves in (
        (left, left_leaves, right_leaves),
        (right, right_leaves, left_leaves),
    ):
        leaf, twin = vertex_ids(own_leaves)
        own_w = neighbors[leaf] & WM
        assert own_w.bit_count() == 2
        assert neighbors[leaf] == neighbors[twin] == own_w | (1 << center)
        assert all(neighbors[w] == own_leaves for w in vertex_ids(own_w))
        expected = {
            mask(parity) | opposite_leaves | own_w | (1 << center)
            for parity in (A[:2], A[2:])
        }
        assert set(t_probes[leaf]) == set(t_probes[twin]) == expected
        w_by_side.append(own_w)
    assert w_by_side[0] ^ w_by_side[1] == WM


if __name__ == "__main__":
    main()
