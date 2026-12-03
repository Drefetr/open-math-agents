"""Replay widths eight and nine for a five-mark maximum with six attached leaves."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import accumulate, repeat

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenSixSpokesFourChosen import (
    LEAVES,
    LOW_GOOD_NONMARKS,
    MARK_LOWS,
    MARKS,
    NONMARKS,
    OptimisticRows,
    SIZE,
)
from Order67FourteenHighMaxTenSixSpokesSixChosen import RootProjection, daughter_masks, label_choices, leaf_domains
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import geometries
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask, triangle_free_atlas
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


EXPECTED_OPTIMISTIC = {
    "pre_cut": 130616,
    "cut": 111601,
    "leaf": 887,
    "maximum_leaf": 830,
    "family": 263,
}
EXPECTED_ROOTS = 253
EXPECTED_EIGHT_OPTIMISTIC = {
    "pre_cut": 983161,
    "cut": 354670,
    "leaf": 48239,
    "maximum_leaf": 17390,
    "family": 9425,
}
EXPECTED_EIGHT_ROOTS = 8874
EXPECTED_EIGHT_GROUPS = 5248
EXPECTED_EIGHT_EXACT = {"rooted_case": 8874, "local": 373, "leaf_family": 118}


def maximum_roots(graph, daughters, caps, supports, counts):
    first = tuple(accumulate(daughters, initial=SIZE))[:-1]
    parents = tuple(i for i, count in enumerate(daughters) if count)
    for selected, inside, outside in supports:
        ell = sum(daughters[i] for i in inside)
        deficit = sum(7 - caps[i] for i in inside)
        if ell > 1 or deficit > 1 + ell:
            continue
        crossings = tuple(daughters[i] + (graph[i] & selected).bit_count() for i in outside)
        for mother in parents:
            if ell and not selected & (1 << mother):
                continue
            counts["pre_cut"] += 1
            # The omitted mark contributes no crossing at its mother.
            shortage = sum(max(0, 2 - count + (i == mother))
                           for i, count in zip(outside, crossings, strict=True))
            allowance = 1 + ell - deficit - shortage
            if allowance >= 0:
                counts["cut"] += 1
                yield selected, mother, selected | (MARKS ^ (1 << first[mother])), allowance


def maximum_leaf_domains(leaves, maximum, good, allowance):
    return {
        i: tuple(row for row in rows
                 if not maximum & (1 << i)
                 or (row[0] & maximum & good).bit_count() <= row[4] + allowance)
        for i, rows in leaves.items()
    }


def optimistic_graph(graph, nonmark_width=4):
    counts = Counter()
    cases = []
    supports = tuple(
        (selected, tuple(vertices(selected)), tuple(vertices(NONMARKS ^ selected)))
        for selected in independent_masks(graph, NONMARKS)
        if selected.bit_count() == nonmark_width
    )
    for _, daughters, _, degrees in geometries((graph,), 0, isolate_count=0):
        # A triple mate needs seven spokes at its daughters' width-seven XII.
        if any(d == 3 and h > 3 for d, h in zip(daughters, degrees, strict=True)):
            continue
        caps = tuple(min(7, 10 - h) for h in degrees)
        roots = tuple(maximum_roots(graph, daughters, caps, supports, counts))
        if not roots:
            continue
        shape = OptimisticRows(graph, daughters)
        leaves = {i: tuple(row for row in shape.rows(i) if row[1] == 12) for i in LEAVES}
        if not all(leaves.values()):
            continue
        # Lowering a shared good label costs the receiver at least as much allowance
        # as it can remove from the optimistic count of shared good highs.
        good = MARKS | mask(i for i, c in enumerate(caps) if (shape.grades[i], c) in LOW_GOOD_NONMARKS)
        for selected, mother, maximum, allowance in roots:
            counts["leaf"] += 1
            domains = maximum_leaf_domains(leaves, maximum, good, allowance)
            if not all(domains.values()):
                continue
            counts["maximum_leaf"] += 1
            if has_high_family(domains, good):
                counts["family"] += 1
                cases.append((graph, daughters, selected, mother))
    return counts, cases


class WidthNineProjection(HighProjection):
    def __init__(self, adjacency, caps, maximum):
        self.maximum = maximum
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in options if row.support == self.maximum)
        if source is not None and (source in LEAVES or (self.degrees[source], low) == (3, 7)):
            return tuple(row for row in options if (row.n, row.support.bit_count()) == (12, 7))
        return options


def exact_case(case):
    graph, daughters, selected, mother = case
    counts = Counter(rooted_case=1)
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    first = tuple(accumulate(daughters, initial=SIZE))[:-1]
    maximum = selected | (MARKS ^ (1 << first[mother]))
    projection = WidthNineProjection(adjacency, caps, maximum)
    representatives = tuple(first[i] for i, count in enumerate(daughters) if count)
    labels = set()
    for anchor, (h, c) in enumerate(zip(degrees, caps, strict=True)):
        if h + c != 10:
            continue
        counts["grade_ten_anchor"] += 1
        domains = tuple(
            (caps[i],) if i == anchor else tuple(range(max(0, 6 - degree), caps[i] + 1))
            for i, degree in enumerate(degrees)
        )
        domains = tight_domains(projection, domains, MARK_LOWS, representatives)
        if domains:
            counts["refined_anchor"] += 1
            labels.update(supported_labels(projection, degrees, domains, representatives))
    WidthNineProjection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    if labels:
        raise ValueError(f"Unexpected exact labels at width nine for {case}: {sorted(labels)}")
    return counts


def exact_width_eight_group(task):
    (graph, daughters), roots = task
    counts = Counter(rooted_case=len(roots))
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    first = tuple(accumulate(daughters, initial=SIZE))[:-1]
    maxima = tuple(selected | (MARKS ^ (1 << first[mother])) for selected, mother in roots)
    projection = RootProjection(adjacency, caps, maxima)
    labels = tuple(label_choices(projection, degrees, caps, daughters))
    RootProjection.patterns.cache_clear()
    RootProjection.compiled_source.cache_clear()
    HighProjection.patterns.cache_clear()
    if not labels:
        return counts

    girls = daughter_masks(daughters)
    supports = tuple((support, tuple(vertices(support)), tuple(vertices(NONMARKS ^ support)))
                     for support in independent_masks(graph, NONMARKS) if 2 <= support.bit_count() <= 4)
    for label in labels:
        sums = projection.sums(label + MARK_LOWS)
        leaves = leaf_domains(graph, degrees, label, girls, supports)
        good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, label, strict=True))
                            if (h + c, c) in LOW_GOOD_NONMARKS)
        # The group admitted a disjunction of roots. Check each individual maximum.
        for row in projection.available(projection.global_options, sums):
            maximum = row.support
            allowance = sums[maximum] - row.raw_floor
            counts["local"] += 1
            domains = maximum_leaf_domains(leaves, maximum, good, allowance)
            if not all(domains.values()) or not has_high_family(domains, good):
                continue
            counts["leaf_family"] += 1

            def row_filter(source, candidate):
                if source == -1:
                    return candidate.support == maximum
                if source in LEAVES or (degrees[source], label[source]) == (3, 7):
                    return (candidate.order, candidate.support.bit_count()) == (12, 7)
                return True

            status, _, _ = overlap_search((graph, daughters, 0, 0, label), row_filter=row_filter,
                                          low_good_types=LOW_GOOD_NONMARKS)
            if status:
                raise ValueError(f"Unexpected joint width-eight case: {graph}, {daughters}, {maximum}, {label}")
    return counts


def replay(workers, width=9):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected graph atlas size: {len(atlas)}")
    optimistic = Counter()
    exact = Counter()
    representatives = {}
    width_name = "eight" if width == 8 else "nine"
    expected_optimistic = EXPECTED_EIGHT_OPTIMISTIC if width == 8 else EXPECTED_OPTIMISTIC
    expected_roots = EXPECTED_EIGHT_ROOTS if width == 8 else EXPECTED_ROOTS
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, (counts, cases) in enumerate(pool.map(optimistic_graph, atlas, repeat(width - 5)), 1):
            optimistic.update(counts)
            for graph, daughters, selected, mother in cases:
                colors = tuple((d, bool(selected & (1 << i)), i == mother)
                               for i, d in enumerate(daughters))
                representatives.setdefault(canonical(graph, labels=colors), (graph, daughters, selected, mother))
            if index % 100 == 0:
                print(f"Scanned {index} of 410 graphs", flush=True)
        if optimistic != expected_optimistic or len(representatives) != expected_roots:
            raise ValueError(f"Unexpected optimistic counts: {optimistic}, {len(representatives)} roots")
        print(f"Optimistic width-{width_name} counts: {dict(optimistic)}, {len(representatives)} roots", flush=True)
        if width == 9:
            for counts in pool.map(exact_case, representatives.values()):
                exact.update(counts)
            print(f"Exact width-nine counts: {dict(exact)}, zero supported labels", flush=True)
            return

        groups = defaultdict(list)
        for graph, daughters, selected, mother in representatives.values():
            groups[graph, daughters].append((selected, mother))
        if len(groups) != EXPECTED_EIGHT_GROUPS:
            raise ValueError(f"Unexpected width-eight geometry count: {len(groups)}")
        for index, counts in enumerate(pool.map(exact_width_eight_group, groups.items(), chunksize=4), 1):
            exact.update(counts)
            if index % 500 == 0:
                print(f"Checked {index} of {len(groups)} width-eight geometries", flush=True)
    if exact != EXPECTED_EIGHT_EXACT:
        raise ValueError(f"Unexpected exact width-eight counts: {exact}")
    print(f"Exact width-eight counts: {dict(exact)}, zero joint profiles", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--width", type=int, choices=(8, 9), default=9)
    args = parser.parse_args()
    replay(args.workers, args.width)
