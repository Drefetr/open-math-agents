"""Replay the eleven-vertex high graph for three exceptional isolated marks."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


OUTSIDE = tuple(range(5, 11))
VERTICES = tuple(range(11))
ROOT = (1 << 5) - 1
ALL_J = (1 << 3) - 1
SUPPORTS = {size: tuple((vertices, sum(1 << v for v in vertices))
                       for vertices in combinations(VERTICES, size))
            for size in (5, 6)}


def rooted_cuts():
    columns = tuple(mask for mask in range(1 << 5) if mask.bit_count() <= 2)
    relabelings = tuple({mask: sum(1 << perm[i] for i in range(5) if mask & (1 << i))
                         for mask in columns} for perm in permutations(range(5)))
    for cut in combinations_with_replacement(columns, 6):
        if sum(mask.bit_count() for mask in cut) < 10:
            continue
        if any(sum(bool(mask & (1 << i)) for mask in cut) < 2 for i in range(5)):
            continue
        if all(cut <= tuple(sorted(rename[mask] for mask in cut))
               for rename in relabelings):
            yield cut


def high_graphs(cut):
    adjacency = [0] * len(VERTICES)
    for outside, column in zip(OUTSIDE, cut, strict=True):
        adjacency[outside] = column
        for inside in range(5):
            if column & (1 << inside):
                adjacency[inside] |= 1 << outside

    eligible = tuple((v, w) for v, w in combinations(OUTSIDE, 2)
                     if not adjacency[v] & adjacency[w])

    def complete(index):
        if index == len(eligible):
            yield tuple(adjacency)
            return
        yield from complete(index + 1)
        v, w = eligible[index]
        if not adjacency[v] & adjacency[w]:
            adjacency[v] |= 1 << w
            adjacency[w] |= 1 << v
            yield from complete(index + 1)
            adjacency[v] ^= 1 << w
            adjacency[w] ^= 1 << v

    yield from complete(0)


def j_supports(adjacency, degree, low_degree, independent):
    for chosen, support in independent:
        if (support & ROOT & low_degree).bit_count() > 3:
            continue
        if any(degree[v] < 2 for v in chosen) or sum(degree[v] - 2 for v in chosen) > 2:
            continue
        if any((adjacency[v] & support).bit_count() > 2 for v in VERTICES):
            continue
        yield support


def possible_r(adjacency, degree, mark, independent):
    mark_bit = 1 << mark
    for chosen, support in independent:
        if support & mark_bit or support & adjacency[mark] != adjacency[mark]:
            continue
        grade_deficit = sum(max(0, 2 - degree[v]) for v in chosen)
        spoke_deficit = sum(max(0, degree[v] - 2) for v in chosen)
        crossings = tuple((adjacency[v] & support).bit_count() for v in VERTICES
                          if v != mark and not support & (1 << v))
        if grade_deficit + sum(max(0, k - 2) for k in crossings) > 1:
            continue
        if spoke_deficit + sum(max(0, 2 - k) for k in crossings) > 3:
            continue
        yield support


def possible_r_omitting_j(adjacency, degree, mark, independent):
    mark_bit = 1 << mark
    for chosen, support in independent:
        if support & mark_bit or support & adjacency[mark] != adjacency[mark]:
            continue
        if any(degree[v] > 2 for v in chosen) or sum(2 - degree[v] for v in chosen) > 2:
            continue
        if any((adjacency[v] & support).bit_count() < 2 for v in VERTICES
               if v != mark and not support & (1 << v)):
            continue
        yield support


def admits_r_with_j_omission(mark_bit, known_good, family, support):
    intersections = tuple((row & support & known_good).bit_count() for row in family)
    for omission, omitted_row in enumerate(family):
        if omitted_row & mark_bit and intersections[omission] > 1:
            continue
        if all(n <= (2 if row & mark_bit else 3)
               for index, (row, n) in enumerate(zip(family, intersections, strict=True))
               if index != omission):
            return True
    return False


def check_j_family(adjacency, degree, family, low_degree, independent):
    used = family[0] | family[1] | family[2]
    known_good = used & low_degree
    for mark in VERTICES:
        mark_bit = 1 << mark
        if degree[mark] != 2 or not used & mark_bit:
            continue
        if any(all((row & support & known_good).bit_count() <= (1 if row & mark_bit else 3)
                   for row in family)
               for support in possible_r(adjacency, degree, mark, independent[5])):
            continue
        if not any(admits_r_with_j_omission(mark_bit, known_good, family, support)
                   for support in possible_r_omitting_j(adjacency, degree, mark, independent[6])):
            return False
    return True


def exact_r_rows(adjacency, degree, low_count, mark, family, known_good, independent):
    mark_bit = 1 << mark
    for z, sizes in ((2, 6), (3, 5)):
        for chosen, support in independent[sizes]:
            if support & mark_bit or support & adjacency[mark] != adjacency[mark]:
                continue
            grade_deficit = sum(9 - degree[v] - low_count[v] for v in chosen)
            spoke_deficit = sum(7 - low_count[v] for v in chosen)
            crossings = tuple((adjacency[v] & support).bit_count() for v in VERTICES
                              if v != mark and not support & (1 << v))
            shortage = sum(max(0, 2 - k) for k in crossings)
            excess = sum(max(0, k - 2) for k in crossings)
            if spoke_deficit + shortage > 3 * (z - 2):
                continue
            allowance = 4 - z - grade_deficit - excess
            if allowance < 0:
                continue
            masks = (ALL_J,) if z == 3 else tuple(ALL_J ^ (1 << j) for j in range(3))
            common = tuple((row & support & known_good).bit_count() for row in family)
            for j_mask in masks:
                if all(not (row & mark_bit and n + (j_mask & (ALL_J ^ (1 << j))).bit_count() > 3)
                       and not (j_mask & (1 << j) and
                                n + (j_mask & (ALL_J ^ (1 << j))).bit_count() > 4 + allowance)
                       for j, (row, n) in enumerate(zip(family, common, strict=True))):
                    yield support, j_mask, allowance


def admits_r_family(domains, known_good):
    def search(remaining):
        if not remaining:
            return True
        mark = min(remaining, key=lambda x: len(remaining[x]))
        for support, j_mask, allowance in remaining[mark]:
            rest = {}
            for other, options in remaining.items():
                if other == mark:
                    continue
                consistent = []
                for other_support, other_j, other_allowance in options:
                    common = (support & other_support & known_good).bit_count() + (j_mask & other_j).bit_count()
                    if support & (1 << other) and common > 3 + allowance:
                        continue
                    if other_support & (1 << mark) and common > 3 + other_allowance:
                        continue
                    consistent.append((other_support, other_j, other_allowance))
                if not consistent:
                    break
                rest[other] = consistent
            else:
                if search(rest):
                    return True
        return False

    return search(domains)


def typed_counts(adjacency, degree, family, independent, counts):
    used = family[0] | family[1] | family[2]
    label_domains = tuple((9 - h,) if used & (1 << v) else
                          range(max(0, 6 - h), min(7, 9 - h) + 1)
                          for v, h in enumerate(degree))
    for low_count in product(*label_domains):
        counts['exact labels'] += 1
        grade = tuple(h + c for h, c in zip(degree, low_count, strict=True))
        known_good = sum(1 << v for v in VERTICES
                         if (grade[v], low_count[v]) in ((9, 7), (9, 6), (8, 7)))
        domains = {mark: tuple(exact_r_rows(adjacency, degree, low_count, mark, family,
                                             known_good, independent))
                   for mark in VERTICES if grade[mark] == 9 and low_count[mark] == 7}
        if all(domains.values()):
            counts['labels with all R locally admissible'] += 1
            if admits_r_family(domains, known_good):
                counts['labels with simultaneous R rows'] += 1


def replay():
    cuts_by_size = Counter()
    counts = Counter()
    for cut in rooted_cuts():
        cuts_by_size[sum(mask.bit_count() for mask in cut)] += 1
        for adjacency in high_graphs(cut):
            counts['high graphs'] += 1
            degree = tuple(mask.bit_count() for mask in adjacency)
            low_degree = sum(1 << v for v in VERTICES if degree[v] <= 3)
            independent = {5: tuple((chosen, support) for chosen, support in SUPPORTS[5]
                                    if all(not adjacency[v] & support for v in chosen))}
            candidates = tuple(j_supports(adjacency, degree, low_degree, independent[5]))
            families = tuple((ROOT, a, b) for a, b in combinations(candidates, 2)
                             if (a & b & low_degree).bit_count() <= 3)
            counts['graphs with isolated family'] += bool(families)
            counts['isolated families'] += len(families)
            if families:
                independent[6] = tuple((chosen, support) for chosen, support in SUPPORTS[6]
                                       if all(not adjacency[v] & support for v in chosen))
            for family in families:
                if check_j_family(adjacency, degree, family, low_degree, independent):
                    counts['families with every R locally admissible'] += 1
                    typed_counts(adjacency, degree, family, independent, counts)
    return (tuple(cuts_by_size[size] for size in (10, 11, 12)), counts)


if __name__ == '__main__':
    cuts, counts = replay()
    expected = {'high graphs': 10721, 'graphs with isolated family': 377,
                'isolated families': 1028, 'families with every R locally admissible': 8,
                'exact labels': 107, 'labels with all R locally admissible': 3,
                'labels with simultaneous R rows': 0}
    if cuts != (7, 7, 10) or any(counts[key] != value for key, value in expected.items()):
        raise RuntimeError(f'Unexpected replay result: {cuts}, {counts}')
    print(f'Root cuts by size: {cuts}')
    for key in expected:
        print(f'{key}: {counts[key]}')
