"""Replay five eight-spoke marks with one pair, one isolate, and distinct mates."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import automorphisms
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


N = 9
NONMARKS = (1 << N) - 1
FULL = (1 << 14) - 1
MARKS = FULL ^ NONMARKS
LEAVES = tuple(range(9, 13))
PAIR = (1 << 11) | (1 << 12)
ISOLATE = 13
MARK_LOWS = (8,) * 5
MAXIMUM_MARKS = MARKS ^ (1 << 12)
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
RANKS = {3: ((12, 4, 63, 6, 3),), 4: ((11, 1, 49, 8, 2), (12, 3, 63, 6, 3))}
MARK_CHOICES = {
    k: tuple(choice for group in combinations(range(N, 14), k)
             if (choice := mask(group)) & PAIR != PAIR)
    for k in (1, 3, 4)
}
EXPECTED_OPTIMISTIC = {
    "geometry": 40937,
    "maximum_geometry": 27175,
    "maximum_roots": 34551,
    "leaf_geometry": 985,
    "maximum_leaf_roots": 835,
    "leaf_family_roots": 691,
    "leaf_family_geometry": 600,
}
EXPECTED_EXACT = {
    "exact_geometry": 600,
    "exact_root": 691,
    "refined_geometry": 0,
    "local_labels": 0,
}


def distinct_mates(graph):
    """Represent unordered mate pairs up to bare W automorphisms."""
    degrees = tuple(row.bit_count() for row in graph)
    if max(degrees) < 2:
        return
    symmetries = tuple(automorphisms(graph))
    visited = set()
    for a, b in combinations(range(N), 2):
        pair = (1 << a) | (1 << b)
        if pair in visited:
            continue
        visited.update((1 << symmetry[a]) | (1 << symmetry[b]) for symmetry in symmetries)
        daughters = tuple(int(bool(pair & (1 << i))) for i in range(N))
        high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
        if max(high) >= 3:
            yield daughters, high, pair


def maximum_options(top, daughters, mate_mask, supports):
    """Use one pair endpoint by symmetry. The chosen W are all unattached."""
    for selected, inside, outside, cut in supports:
        if selected & mate_mask:
            continue
        deficit = sum(7 - top[i] for i in inside)
        if deficit > 1:
            continue
        shortages = sum(max(0, 2 - daughters[i] - q) for i, q in zip(outside, cut, strict=True))
        allowance = 1 - deficit - shortages
        if allowance >= 0:
            yield selected | MAXIMUM_MARKS, allowance


def leaf_options(adjacency, grades, labels, supports):
    rows = {i: [] for i in LEAVES}
    for selected, inside, _, _ in supports:
        width = len(inside)
        if width not in RANKS:
            continue
        barred = 0
        for i in inside:
            barred |= adjacency[i] & MARKS
        deficit = sum(8 - labels[i] for i in inside)
        grade = sum(grades[i] for i in inside)
        for order, k, floor, cap, slots in RANKS[width]:
            if grade + 9 * k < floor or deficit > cap:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                high_grade = grade + 9 * k - bool(marks & (1 << ISOLATE))
                if high_grade < floor:
                    continue
                support = selected | marks
                sources = tuple(i for i in LEAVES if not support & (1 << i) and adjacency[i] & support)
                if not sources:
                    continue
                excess = 0
                shortage = 0
                for i in vertices(FULL ^ support):
                    q = (adjacency[i] & support).bit_count()
                    excess += max(0, q - 2)
                    shortage += max(0, 2 - q)
                # The source has one high crossing. Its shortage is omitted.
                allowance = high_grade - floor - excess
                if deficit + shortage <= cap + 1 and allowance >= 0:
                    row = (support, order, 8 - slots, allowance, slots)
                    for i in sources:
                        rows[i].append(row)
    return rows


def optimistic_graph(graph):
    counts = Counter()
    seeds = []
    supports = []
    for selected in independent_masks(graph, NONMARKS):
        if not 3 <= selected.bit_count() <= 7:
            continue
        outside = tuple(vertices(NONMARKS ^ selected))
        supports.append((selected, tuple(vertices(selected)), outside,
                         tuple((graph[i] & selected).bit_count() for i in outside)))
    for daughters, degrees, mate_mask in distinct_mates(graph):
        counts["geometry"] += 1
        caps = tuple(min(7, 10 - h) for h in degrees)
        maxima = tuple(maximum_options(caps, daughters, mate_mask, supports))
        if not maxima:
            continue
        counts["maximum_geometry"] += 1
        counts["maximum_roots"] += len(maxima)
        adjacency = explicit_adjacency(graph, daughters, 1) + (0,)
        labels = caps + MARK_LOWS
        grades = tuple(a.bit_count() + c for a, c in zip(adjacency, labels, strict=True))
        leaves = leaf_options(adjacency, grades, labels, supports)
        if not all(leaves.values()):
            continue
        counts["leaf_geometry"] += 1
        good = MARKS | mask(i for i, c in enumerate(caps) if (grades[i], c) in GOOD_TYPES)
        roots = []
        for maximum, allowance in maxima:
            domains = leaf_overlap(leaves, maximum, allowance, good)
            if not all(domains.values()):
                continue
            counts["maximum_leaf_roots"] += 1
            if has_high_family(domains, good):
                counts["leaf_family_roots"] += 1
                roots.append(maximum)
        if roots:
            counts["leaf_family_geometry"] += 1
            seeds.append((graph, daughters, tuple(roots)))
    return counts, seeds


def leaf_overlap(leaves, maximum, allowance, good):
    # Each lowering that removes a common low-good vertex also costs a unit
    # of the chosen row's raw allowance. Upper labels relax exact comparisons.
    return {i: tuple(row for row in rows if not maximum & (1 << i)
                     or (row[0] & maximum & good).bit_count() <= row[4] + allowance)
            for i, rows in leaves.items()}


def required_rank(source, degree, low, order, support):
    width = (support & NONMARKS).bit_count()
    total = support.bit_count()
    if source in LEAVES:
        return (order, total, width) == (11, 5, 4) or (order, total) == (12, 7) and width in (3, 4)
    if source < N and (degree, low) == (3, 7):
        return (order, total) == (12, 7) and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adjacency, caps, maxima):
        self.maxima = frozenset(maxima)
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if required_rank(source, self.degrees[source], low, row.n, row.support))


def exact_geometry(case):
    graph, daughters, maxima = case
    counts = Counter(exact_geometry=1, exact_root=len(maxima), refined_geometry=0, local_labels=0)
    adjacency = explicit_adjacency(graph, daughters, 1) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[:N])
    caps = tuple(min(7, 10 - h) for h in degrees)
    shape = Projection(adjacency, caps, maxima)
    ranges = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    domains = tight_domains(shape, ranges, MARK_LOWS, (*LEAVES, ISOLATE))
    if domains and any(h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)):
        counts["refined_geometry"] += 1
        counts["local_labels"] += sum(
            any(h + c == 10 for h, c in zip(degrees, label, strict=True))
            for label in supported_labels(shape, degrees, domains, (*LEAVES, ISOLATE))
        )
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    return counts


def replay(workers):
    atlas = triangle_free_atlas(N)
    if len(atlas) != 1897:
        raise ValueError(f"Unexpected nonmark atlas size {len(atlas)}")
    top = Counter()
    exact = Counter()
    seeds = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, (stats, cases) in enumerate(pool.map(optimistic_graph, atlas, chunksize=4), 1):
            top.update(stats)
            seeds.extend(cases)
            if index % 200 == 0:
                print(f"Scanned {index} of {len(atlas)} nonmark graphs", flush=True)
        if top != EXPECTED_OPTIMISTIC or len(seeds) != EXPECTED_EXACT["exact_geometry"]:
            raise ValueError(f"Unexpected optimistic counts {top}")
        print(f"Optimistic counts {dict(top)}", flush=True)
        for index, counts in enumerate(pool.map(exact_geometry, seeds, chunksize=4), 1):
            exact.update(counts)
            if index % 100 == 0:
                print(f"Checked {index} of {len(seeds)} exact geometries", flush=True)
    if exact != EXPECTED_EXACT:
        raise ValueError(f"Unexpected exact counts {exact}")
    print(f"Exact counts {dict(exact)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
