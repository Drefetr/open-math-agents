"""Replay width nine for a five-mark maximum with six attached leaves."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import accumulate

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
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import geometries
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


def optimistic_graph(graph):
    counts = Counter()
    cases = []
    supports = tuple(
        (selected, tuple(vertices(selected)), tuple(vertices(NONMARKS ^ selected)))
        for selected in independent_masks(graph, NONMARKS)
        if selected.bit_count() == 4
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
            domains = {
                i: tuple(row for row in rows
                         if not maximum & (1 << i)
                         or (row[0] & maximum & good).bit_count() <= row[4] + allowance)
                for i, rows in leaves.items()
            }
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


def replay(workers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 410:
        raise ValueError(f"Unexpected graph atlas size: {len(atlas)}")
    optimistic = Counter()
    exact = Counter()
    representatives = {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, (counts, cases) in enumerate(pool.map(optimistic_graph, atlas), 1):
            optimistic.update(counts)
            for graph, daughters, selected, mother in cases:
                colors = tuple((d, bool(selected & (1 << i)), i == mother)
                               for i, d in enumerate(daughters))
                representatives.setdefault(canonical(graph, labels=colors), (graph, daughters, selected, mother))
            if index % 100 == 0:
                print(f"Scanned {index} of 410 graphs", flush=True)
        if optimistic != EXPECTED_OPTIMISTIC or len(representatives) != EXPECTED_ROOTS:
            raise ValueError(f"Unexpected optimistic counts: {optimistic}, {len(representatives)} roots")
        print(f"Optimistic width-nine counts: {dict(optimistic)}, {len(representatives)} roots", flush=True)
        for counts in pool.map(exact_case, representatives.values()):
            exact.update(counts)
    print(f"Exact width-nine counts: {dict(exact)}, zero supported labels", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    replay(parser.parse_args().workers)
