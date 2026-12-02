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


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("eight_spokes", type=int, choices=tuple(EXPECTED))
    args = parser.parse_args()
    result = replay(args.eight_spokes)
    print(args.eight_spokes, *result, flush=True)
    if result != EXPECTED[args.eight_spokes]:
        raise ValueError(f"Unexpected counts or residual graphs for {args.eight_spokes}")


if __name__ == "__main__":
    main()
