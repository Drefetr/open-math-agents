"""Necessary high projections at maximum bare degree nine and many eight spokes."""

from collections import Counter
from itertools import combinations, permutations, product


def compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, n - 1):
            yield (first, *rest)


def complement_graphs(n):
    edges = tuple(combinations(range(n), 2))
    for included in product((False, True), repeat=len(edges)):
        neighbors = [set() for _ in range(n)]
        for (i, j), keep in zip(edges, included):
            if keep:
                neighbors[i].add(j)
                neighbors[j].add(i)
        if any(neighbors[i] & neighbors[j] for i, j in edges if j in neighbors[i]):
            continue
        yield neighbors


def support_rows(adjacency, external, paired, isolated):
    other = range(len(external))
    for choose_other in product((False, True), repeat=len(external)):
        selected = {i for i in other if choose_other[i]}
        if any(adjacency[i] & selected for i in selected):
            continue
        available = tuple(range(external[i] + 1) if i not in selected else (0,) for i in other)
        key = tuple(sorted(selected))
        for outside in product(*available):
            low_degree_cut = sum(external[i] if i in selected else 2 * (external[i] - outside[i])
                                 for i in other)
            other_cut = tuple(len(adjacency[i] & selected) + outside[i]
                              for i in other if i not in selected)
            shortage = low_degree_cut + sum(max(0, 2 - count) for count in other_cut)
            excess = sum(max(0, count - 2) for count in other_cut)
            mates = tuple(i for i in key if external[i])
            for pair_count in range(paired + 1):
                leaf_count = pair_count + sum(outside)
                for isolate_count in range(isolated + 1):
                    t = len(key) + leaf_count + isolate_count
                    if t not in range(7, 14):
                        continue
                    d = shortage + 4 * paired - 3 * pair_count + 2 * (isolated - isolate_count)
                    grade = 9 * leaf_count + 8 * isolate_count
                    yield key, t, grade, d, excess, mates, pair_count > 0


def options(rows, cs, bs, paired, external):
    leaf_marks = {-1} if paired else set()
    leaf_marks.update(i for i, count in enumerate(external) if count)
    remaining = leaf_marks.copy()
    maximum = False
    for selected, t, base_grade, shortage, excess, mates, paired_chosen in rows:
        grade = base_grade + sum(bs[i] for i in selected)
        deficit = sum(8 - cs[i] for i in selected)
        if 65 + grade - 5 * t >= 95 + excess and deficit + shortage <= t - 2 and t <= 13:
            maximum = True
        if t == 7 and grade >= 63 + excess and deficit + shortage - 1 <= 6:
            remaining.difference_update(mates)
            if paired_chosen:
                remaining.discard(-1)
        if t == 9 and grade >= 78 + excess and deficit + shortage - 1 <= 3:
            remaining.difference_update(mates)
            if paired_chosen:
                remaining.discard(-1)
        if maximum and not remaining:
            return True, True
    return maximum, not remaining


def canonical(adjacency, external, paired, isolated, low_counts):
    size = len(adjacency)
    return min(
        (tuple((i, j) for i, j in combinations(range(size), 2)
               if order[j] in adjacency[order[i]]),
         tuple(external[i] for i in order), paired, isolated,
         tuple(low_counts[i] for i in order))
        for order in permutations(range(size))
    )


def replay(n):
    complement = 14 - n
    counts = Counter()
    residues = set()
    for adjacency in complement_graphs(complement):
        for p in range(n // 2 + 1):
            for total in range(n - 2 * p + 1):
                if p == total == 0:
                    continue
                for outside in compositions(total, complement):
                    j = n - 2 * p - total
                    if any(len(adjacency[i]) + outside[i] > 9 for i in range(complement)):
                        continue
                    counts["shapes"] += 1
                    rows = tuple(support_rows(adjacency, outside, p, j))
                    h = tuple(len(adj) + leaves for adj, leaves in zip(adjacency, outside))
                    domains = tuple(range(max(0, 6 - degree), min(7, 9 - degree) + 1) for degree in h)
                    for cs in product(*domains):
                        bs = tuple(c + degree for c, degree in zip(cs, h))
                        counts["labels"] += 1
                        maximum, v_options = options(rows, cs, bs, p, outside)
                        counts["has_maximum"] += maximum
                        counts["all_leaf_options"] += v_options
                        if maximum and v_options:
                            counts["survivors"] += 1
                            residues.add(canonical(adjacency, outside, p, j, cs))
    return dict(counts), tuple(sorted(residues))


EXPECTED = {
    12: (dict(shapes=462, labels=5297, has_maximum=5194, all_leaf_options=2, survivors=1),
         (((), (2, 2), 4, 0, (7, 7)),)),
    11: (dict(shapes=5253, labels=226872, has_maximum=222834, all_leaf_options=14, survivors=11),
         (((), (2, 2, 2), 1, 3, (7, 7, 7)),
          ((), (2, 2, 2), 2, 1, (7, 7, 7)),
          ((), (2, 2, 3), 2, 0, (7, 7, 6)),
          (((0, 1),), (1, 2, 2), 3, 0, (7, 6, 7)))),
}



# The first eleven-eight-spoke shape is excluded by the five-versus-four overlap.
COVERAGE_CASES = {
    "three-paths": 1,
    "three-leaf": 2,
    "joined": 3,
}
EXPECTED_COVERAGE = {
    "three-paths": (1524, 54, (4,) * 6, {"nodes": 9, "coverage": 16}),
    "three-leaf": (1400, 54, (12,) * 4 + (4,) * 3, {"nodes": 121, "coverage": 504}),
    "joined": (1383, 75, (16,) + (8,) * 4 + (40,) * 6, {"nodes": 233, "coverage": 600}),
}
HIGHS = tuple(range(14))


def bits(indices):
    return sum(1 << i for i in indices)


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def labeled_graph(residue):
    core, external, paired, isolated, low_counts = residue
    edges = list(core)
    first_leaf = len(low_counts)
    end = first_leaf
    for vertex, count in enumerate(external):
        edges.extend((vertex, leaf) for leaf in range(end, end + count))
        end += count
    end_attached = end
    for _ in range(paired):
        edges.append((end, end + 1))
        end += 2
    neighbors = [0] * len(HIGHS)
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    # All leaves have exact XII in the joined graph. The disjoint graphs
    # impose XII only at the leaves attached to one of the three centers.
    marks = tuple(range(first_leaf, end if core else end_attached))
    low_good = bits(i for i in HIGHS if core or i >= first_leaf or low_counts[i] == 7)
    return neighbors, (*low_counts, *(8,) * (end - first_leaf + isolated)), marks, low_good


def independent_masks(neighbors, sizes):
    for size in sizes:
        for vertices in combinations(HIGHS, size):
            support = bits(vertices)
            if not any(neighbors[v] & support for v in vertices):
                yield support


def coverage_replay(case):
    residue = EXPECTED[11][1][COVERAGE_CASES[case]]
    neighbors, low_counts, marks, low_good = labeled_graph(residue)
    grades = tuple(c + row.bit_count() for c, row in zip(low_counts, neighbors))
    lows = tuple(independent_masks(neighbors, range(2, 6)))
    containing = tuple(bits(i for i, row in enumerate(lows) if row & (1 << v))
                       for v in HIGHS)
    marked = bits(marks)
    required = []
    for i, j in combinations(HIGHS, 2):
        pair = (1 << i) | (1 << j)
        if not pair & marked or pair & ~low_good:
            continue
        if neighbors[i] & (1 << j) or neighbors[i] & neighbors[j]:
            continue
        required.append(containing[i] & containing[j])

    options = []
    choices = {i: [] for i in marks}
    for support in independent_masks(neighbors, (7,)):
        deficit = sum(8 - low_counts[v] for v in members(support))
        if sum(grades[v] for v in members(support)) != 63:
            continue
        omitted = tuple(v for v in HIGHS if not support & (1 << v))
        crossings = tuple((neighbors[v] & support).bit_count() for v in omitted)
        # Each leaf mark retains its mate and hence accounts for one shortage.
        if any(d > 2 for d in crossings) or deficit + sum(2 - d for d in crossings) - 1 > 6:
            continue
        saturated = bits(v for v, d in zip(omitted, crossings) if d == 2)
        for mark in marks:
            if support & (1 << mark) or not support & neighbors[mark]:
                continue
            if support & ~neighbors[mark] & ~low_good:
                raise ValueError("Every new high at an exact mark must be low-good")
            available = 0
            for index, low in enumerate(lows):
                hits = (low & support).bit_count()
                if hits > 2:
                    continue
                if low & (1 << mark) and (hits == 1 or (hits == 0 and low & saturated)):
                    continue
                available |= 1 << index
            choices[mark].append(len(options))
            options.append((mark, support, available))

    conflicts = []
    for mark, support, _ in options:
        incompatible = []
        for k, (other_mark, other_support, _) in enumerate(options):
            chooses_mark = support & (1 << other_mark) or other_support & (1 << mark)
            shared = (support & other_support & low_good).bit_count()
            if mark == other_mark or (chooses_mark and shared > 3):
                incompatible.append(k)
        conflicts.append(bits(incompatible))

    counts = Counter()

    def visit(remaining, available):
        counts["nodes"] += 1
        if not remaining:
            return True
        mark = min(remaining, key=lambda i: remaining[i].bit_count())
        for k in members(remaining[mark]):
            allowed = available & options[k][2]
            if not all(pair & allowed for pair in required):
                counts["coverage"] += 1
                continue
            rest = {i: domain & ~conflicts[k] for i, domain in remaining.items() if i != mark}
            if not all(rest.values()):
                counts["overlap"] += 1
                continue
            if visit(rest, allowed):
                return True
        return False

    if visit({i: bits(choices[i]) for i in marks}, (1 << len(lows)) - 1):
        raise ValueError(f"Surviving support family for {case}")
    return len(lows), len(required), tuple(map(len, choices.values())), dict(counts)

def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("eight_spokes", nargs="?", type=int, choices=tuple(EXPECTED))
    parser.add_argument("--coverage", action="store_true",
                        help="check common-low coverage for the three eleven-eight-spoke shapes")
    args = parser.parse_args()
    if args.coverage:
        if args.eight_spokes not in (None, 11):
            parser.error("--coverage checks graphs with eleven eight-spoke highs")
        for case in COVERAGE_CASES:
            result = coverage_replay(case)
            if result != EXPECTED_COVERAGE[case]:
                raise ValueError(f"Unexpected common-low coverage counts for {case}: {result}")
            print(case, *result, flush=True)
        return
    if args.eight_spokes is None:
        parser.error("specify a count of eight-spoke highs or --coverage")
    result = replay(args.eight_spokes)
    print(args.eight_spokes, *result, flush=True)
    if result != EXPECTED[args.eight_spokes]:
        raise ValueError(f"Unexpected counts or residual graphs for {args.eight_spokes}")


if __name__ == "__main__":
    main()
