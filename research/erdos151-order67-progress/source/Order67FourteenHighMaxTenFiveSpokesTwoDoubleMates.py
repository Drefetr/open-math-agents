"""Replay five eight-spoke marks with one isolate and two distinct double mates."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import automorphisms
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


N = 9
FULL = (1 << 14) - 1
NONMARKS = (1 << N) - 1
MARKS = FULL ^ NONMARKS
LEAVES = (9, 10, 11, 12)
ISOLATE = 13
FIRST_SISTERS = (1 << 9) | (1 << 10)
SECOND_SISTERS = (1 << 11) | (1 << 12)
MARK_LOWS = (8,) * 5
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
EXPECTED_OPTIMISTIC = {
    "geometry": 41085,
    "leaf_geometry": 741,
    "maximum_geometry": 741,
    "maximum_roots": 5534,
    "maximum_leaf_roots": 4010,
    "leaf_family_roots": 2536,
    "leaf_family_geometry": 551,
    "root_all": 2257,
    "root_omit_isolate": 141,
    "root_omit_daughter": 138,
}
EXPECTED_EXACT = {
    "exact_geometry": 551,
    "exact_root": 2536,
    "refined_geometry": 3,
    "local_labels": 21,
    "local_root_labels": 29,
    "joint": 0,
}


def double_mates(graph):
    degrees = tuple(row.bit_count() for row in graph)
    if max(degrees) == 0:
        return
    symmetries = tuple(automorphisms(graph))
    visited = set()
    for a, b in combinations(range(N), 2):
        mates = (1 << a) | (1 << b)
        if mates in visited:
            continue
        visited.update((1 << symmetry[a]) | (1 << symmetry[b]) for symmetry in symmetries)
        daughters = tuple(2 if mates & (1 << i) else 0 for i in range(N))
        high = tuple(h + d for h, d in zip(degrees, daughters, strict=True))
        yield daughters, high, a, b


def independent_supports(graph):
    supports = []
    for selected in independent_masks(graph, NONMARKS):
        if 3 <= selected.bit_count() <= 7:
            outside = tuple(vertices(NONMARKS ^ selected))
            supports.append((selected, tuple(vertices(selected)), outside,
                             tuple((graph[i] & selected).bit_count() for i in outside)))
    return supports


def maximum_options(caps, daughters, a, b, supports):
    mates = (1 << a) | (1 << b)
    # Omitted sisters give isomorphic roots. Keep a daughter omission at each mate.
    marks = (
        (MARKS, None, 3, "all"),
        (MARKS ^ (1 << ISOLATE), None, 0, "omit_isolate"),
        (MARKS ^ (1 << 9), a, 0, "omit_daughter"),
        (MARKS ^ (1 << 11), b, 0, "omit_daughter"),
    )
    for selected, inside, outside, cut in supports:
        if selected & mates:
            continue
        deficit = sum(7 - caps[i] for i in inside)
        if deficit > 3:
            continue
        crossings = tuple(q + daughters[i] for i, q in zip(outside, cut, strict=True))
        for chosen_marks, omitted_mate, base, kind in marks:
            if deficit > base:
                continue
            shortage = sum(max(0, 2 - q + (i == omitted_mate))
                           for i, q in zip(outside, crossings, strict=True))
            allowance = base - deficit - shortage
            if allowance >= 0:
                yield selected | chosen_marks, allowance, kind


def leaf_options(caps, a, b, supports):
    rows = {i: [] for i in LEAVES}
    mates = (1 << a) | (1 << b)
    for selected, inside, outside, cut in supports:
        parent = selected & mates
        if len(inside) != 4 or parent.bit_count() != 1:
            continue
        deficit = sum(7 - caps[i] for i in inside)
        if deficit > 1:
            continue
        if parent == 1 << a:
            chosen_marks, other, sources = SECOND_SISTERS, b, (9, 10)
        else:
            chosen_marks, other, sources = FIRST_SISTERS, a, (11, 12)
        # The remaining sister gives one shortage at the leaf row. Raw and cap coincide.
        shortage = sum(max(0, 2 - q) for i, q in zip(outside, cut, strict=True) if i != other)
        allowance = 1 - deficit - shortage
        if allowance >= 0:
            row = selected | chosen_marks | (1 << ISOLATE), 12, 5, allowance, 3
            for source in sources:
                rows[source].append(row)
    return rows


def root_leaf_domains(leaves, maximum, allowance, good):
    return {i: tuple(row for row in rows if not maximum & (1 << i)
                     or (row[0] & maximum & good).bit_count() <= row[4] + allowance)
            for i, rows in leaves.items()}


def optimistic_graph(graph):
    counts = Counter()
    seeds = []
    supports = independent_supports(graph)
    for daughters, degrees, a, b in double_mates(graph):
        counts["geometry"] += 1
        if max(degrees) < 3:
            continue
        caps = tuple(min(7, 10 - h) for h in degrees)
        leaves = leaf_options(caps, a, b, supports)
        if not all(leaves.values()):
            continue
        counts["leaf_geometry"] += 1
        maxima = tuple(maximum_options(caps, daughters, a, b, supports))
        if not maxima:
            continue
        counts["maximum_geometry"] += 1
        counts["maximum_roots"] += len(maxima)
        # A lost top-label low-good intersection costs at least as much receiver allowance.
        good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                            if (h + c, c) in GOOD_TYPES)
        roots = []
        for maximum, allowance, kind in maxima:
            domains = root_leaf_domains(leaves, maximum, allowance, good)
            if not all(domains.values()):
                continue
            counts["maximum_leaf_roots"] += 1
            if has_high_family(domains, good):
                counts["leaf_family_roots"] += 1
                counts[f"root_{kind}"] += 1
                roots.append(maximum)
        if roots:
            counts["leaf_family_geometry"] += 1
            seeds.append((graph, daughters, tuple(roots)))
    return counts, seeds


def rank_allowed(source, high, low, order, support):
    if source in LEAVES:
        return (order, support.bit_count(), (support & NONMARKS).bit_count()) == (12, 7, 4)
    if source < N and (high, low) == (3, 7):
        return (order, support.bit_count()) == (12, 7) and (support & NONMARKS).bit_count() in (3, 4)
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
        return tuple(row for row in rows if rank_allowed(source, self.degrees[source], low, row.n, row.support))


def exact_geometry(case):
    graph, daughters, maxima = case
    counts = Counter(exact_geometry=1, exact_root=len(maxima), refined_geometry=0, local_labels=0,
                     local_root_labels=0, joint=0)
    adjacency = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[:N])
    caps = tuple(min(7, 10 - h) for h in degrees)
    shape = Projection(adjacency, caps, maxima)
    ranges = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    domains = tight_domains(shape, ranges, MARK_LOWS, (*LEAVES, ISOLATE))
    labels = ()
    if domains and any(h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)):
        counts["refined_geometry"] += 1
        labels = tuple(label for label in supported_labels(shape, degrees, domains, (*LEAVES, ISOLATE))
                       if any(h + c == 10 for h, c in zip(degrees, label, strict=True)))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    counts["local_labels"] += len(labels)
    for label in labels:
        lows = label + MARK_LOWS
        sums = shape.sums(lows)
        record = graph, daughters, 0, 1, label
        for option in shape.available(shape.global_options, sums):
            counts["local_root_labels"] += 1

            def row_filter(source, row):
                if source == -1:
                    return row.support == option.support
                return rank_allowed(source, adjacency[source].bit_count(), lows[source], row.order, row.support)

            status, _, _ = overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)
            if status:
                raise ValueError(f"Unexpected joint terminal profile {record}, root {option.support}")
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
