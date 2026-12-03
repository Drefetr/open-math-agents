"""Replay rooted XI and XII for five leaves at mates of sizes two, two, one."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations_with_replacement, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenFiveSpokesTripleMate import (
    GOOD_TYPES, LEAVES, MARK_LOWS, MARKS, SIZE, W, support_parameters,
)
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from order67_ten_eight_replay.projection import has_high_family


XI_C = (2, 2, 0, 0, 1, 0, 0, 0, 0)
XI_B = (2, 1, 0, 0, 2, 0, 0, 0, 0)
XII = (2, 0, 0, 0, 2, 1, 0, 0, 0)
ROOT_SOURCE = 9
ROOT_W = 15
SPECS = (
    ("XI_c_short_C", 11, XI_C, (13,), None, 4),
    ("XI_c_short_unattached", 11, XI_C, (13,), None, 5),
    ("XI_c_D_A", 11, XI_C, (13,), 0, None),
    ("XI_c_D_B", 11, XI_C, (13,), 1, None),
    ("XI_c_D_unattached", 11, XI_C, (13,), 2, None),
    ("XI_b", 11, XI_B, (12,), None, None),
    ("XII_all_c7", 12, XII, (11, 12, 13), None, None),
    ("XII_A_c6", 12, XII, (11, 12, 13), 0, None),
    ("XII_unattached_c6", 12, XII, (11, 12, 13), 1, None),
)
TOP_STAGES = ("margins", "labeled_cuts", "rooted_cuts", "labeled_graphs", "rooted_graphs",
              "grade_ten_possible", "top_maximum", "top_maximum_roots", "top_leaf", "top_T",
              "top_family", "top_family_roots")
EXPECTED_TOP = {
    "XI_c_short_C": (1, 28, 2, 119, 51, 51, 51, 416, 51, 6, 3, 11),
    "XI_c_short_unattached": (1, 68, 10, 370, 213, 213, 213, 1475, 200, 47, 14, 46),
    "XI_c_D_A": (1, 136, 6, 136, 71, 71, 71, 518, 66, 6, 4, 10),
    "XI_c_D_B": (1, 136, 6, 136, 71, 71, 71, 518, 66, 6, 4, 10),
    "XI_c_D_unattached": (1, 48, 6, 60, 36, 36, 36, 292, 32, 0, 0, 0),
    "XI_b": (1, 136, 6, 136, 71, 71, 71, 578, 20, 0, 0, 0),
    "XII_all_c7": (172, 4286, 982, 36775, 30866, 30863, 30863, 175535, 8523, 1137, 356, 672),
    "XII_A_c6": (100, 6162, 874, 21462, 16978, 16975, 16975, 86494, 5314, 970, 289, 439),
    "XII_unattached_c6": (145, 3899, 1000, 18044, 14011, 14009, 14009, 58496, 3235, 582, 184, 363),
}
EXPECTED_TOP_TOTAL = (423, 14899, 2892, 77238, 62368, 62360, 62360, 324322, 17507, 2754, 854, 1551)
EXACT_STAGES = ("exact_geometry", "exact_roots", "local_labels", "refined_geometry", "local_root_labels", "joint")
EXPECTED_EXACT = {
    "XI_c_short_C": (3, 11, 0, 0, 0, 0),
    "XI_c_short_unattached": (14, 46, 2, 2, 12, 0),
    "XI_c_D_A": (4, 10, 0, 0, 0, 0),
    "XI_c_D_B": (4, 10, 0, 0, 0, 0),
    "XI_c_D_unattached": (0, 0, 0, 0, 0, 0),
    "XI_b": (0, 0, 0, 0, 0, 0),
    "XII_all_c7": (356, 672, 64, 38, 147, 0),
    "XII_A_c6": (289, 439, 18, 8, 20, 0),
    "XII_unattached_c6": (184, 363, 20, 4, 29, 0),
}
EXPECTED_EXACT_TOTAL = (854, 1551, 104, 52, 208, 0)


def xii_margins(daughters, fixed_lows):
    extra_deficit = sum(7 - c for c in fixed_lows)
    by_total = defaultdict(list)
    for b, c in product(range(5), repeat=2):
        for unattached in combinations_with_replacement(range(1, 5), 3):
            shortage = max(0, 1 - c) + sum(max(0, 2 - q) for q in unattached)
            if shortage <= 1 - extra_deficit:
                columns = (b, c, *unattached)
                by_total[sum(columns)].append(columns)
    row_bounds = tuple(10 - c - daughters[i] for i, c in enumerate(fixed_lows))
    for rows in product(*(range(upper + 1) for upper in row_bounds)):
        if any(rows[i] > rows[j] for i in range(1, 4) for j in range(i + 1, 4)
               if fixed_lows[i] == fixed_lows[j]):
            continue
        for columns in by_total[sum(rows)]:
            yield rows, columns


def xi_margins(daughters, six, short):
    rows = tuple(3 + (i == six) - daughters[i] for i in range(4))
    columns = tuple(2 - (i == 4) - (i == short) for i in range(4, 9))
    if sum(rows) != sum(columns):
        raise ValueError(f"Inconsistent XI margins {rows}, {columns}")
    yield rows, columns


def rooted_geometries(order, daughters, six, short, counts):
    fixed_lows = tuple(7 - (i == six) for i in range(4))
    # Distinguish the source's mate even when the other double mate is also selected.
    colors = tuple((d, i < 4, i == 0, i == six) for i, d in enumerate(daughters))
    margins = xi_margins(daughters, six, short) if order == 11 else xii_margins(daughters, fixed_lows)
    seen_cuts = set()
    seen_graphs = set()
    for left, right in margins:
        counts["margins"] += 1
        for cut in bipartite_cuts(left, right):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in seen_cuts:
                continue
            seen_cuts.add(key)
            counts["rooted_cuts"] += 1
            for graph in finish_cuts(cut):
                counts["labeled_graphs"] += 1
                key = canonical(graph, labels=colors)
                if key in seen_graphs:
                    continue
                seen_graphs.add(key)
                counts["rooted_graphs"] += 1
                yield graph, fixed_lows


def rank_allowed(source, high, low, order, support, root_order, root_support):
    if source == ROOT_SOURCE:
        return (order, support) == (root_order, root_support)
    width = (support & W).bit_count()
    if source in LEAVES:
        return (order, support.bit_count(), width) == (11, 5, 4) or (
            (order, support.bit_count()) == (12, 7) and width in (3, 4)
        )
    if source < SIZE and (high, low) == (3, 7):
        return (order, support.bit_count()) == (12, 7) and width in (2, 3, 4)
    return True


def upper_rows(adjacency, cuts, forced_t, root_order, root_support):
    domains = {}
    for source in (*LEAVES, *forced_t):
        high = adjacency[source].bit_count()
        low = 7 if source in forced_t else 8
        rows = []
        for support, order, grade, charge, excess in cuts:
            if support & (1 << source) or adjacency[source] & ~support:
                continue
            if not rank_allowed(source, high, low, order, support, root_order, root_support):
                continue
            floor, cap, slots = ((65, 6, 2) if source in forced_t else
                                 (49, 8, 2) if order == 11 else (63, 6, 3))
            if charge - max(0, 2 - high) > cap:
                continue
            allowance = grade - floor - excess + max(0, high - 2)
            if allowance >= 0:
                rows.append((support, order, 5 if order == 12 else 6, allowance, slots))
        domains[source] = tuple(rows)
    return domains


def caps_for(graph, daughters, fixed_lows):
    degrees = tuple(row.bit_count() + count for row, count in zip(graph, daughters, strict=True))
    caps = fixed_lows + tuple(min(7, 10 - h) for h in degrees[4:])
    return degrees, caps


def top_check(graph, daughters, fixed_lows, root_order, root_support, counts):
    degrees, caps = caps_for(graph, daughters, fixed_lows)
    if max(h + c for h, c in zip(degrees, caps, strict=True)) != 10:
        return ()
    counts["grade_ten_possible"] += 1
    adjacency, maxima, cuts = support_parameters(graph, daughters, caps)
    if not maxima:
        return ()
    counts["top_maximum"] += 1
    counts["top_maximum_roots"] += len(maxima)
    forced_t = tuple(i for i in range(4) if (degrees[i], caps[i]) == (3, 7))
    domains = upper_rows(adjacency, cuts, forced_t, root_order, root_support)
    if not all(domains[i] for i in LEAVES):
        return ()
    counts["top_leaf"] += 1
    if not all(domains.values()):
        return ()
    counts["top_T"] += 1
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    surviving = []
    for maximum, allowance in maxima:
        restricted = {
            i: tuple(row for row in rows if not maximum & (1 << i)
                     or (maximum & row[0] & good).bit_count() <= allowance + row[4])
            for i, rows in domains.items()
        }
        if has_high_family(restricted, good):
            surviving.append(maximum)
    if surviving:
        counts["top_family"] += 1
        counts["top_family_roots"] += len(surviving)
    return tuple(surviving)


class Projection(HighProjection):
    def __init__(self, adjacency, caps, root_order, root_support, maxima):
        self.root_order = root_order
        self.root_support = root_support
        self.maxima = frozenset(maxima)
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in options if row.support in self.maxima)
        if source is None:
            return options
        return tuple(row for row in options if rank_allowed(source, self.degrees[source], low, row.n,
                                                             row.support, self.root_order, self.root_support))


def exact_check(case):
    graph, daughters, fixed, root_order, root_support, maxima = case
    counts = Counter(exact_geometry=1, exact_roots=len(maxima))
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees, caps = caps_for(graph, daughters, fixed)
    shape = Projection(adjacency, caps, root_order, root_support, maxima)
    domains = tuple((caps[i],) if i < 4 else tuple(range(max(0, 6 - h), caps[i] + 1))
                    for i, h in enumerate(degrees))
    refined = tight_domains(shape, domains, MARK_LOWS, LEAVES)
    labels = ()
    if refined and any(h + max(domain) == 10 for h, domain in zip(degrees, refined, strict=True)):
        counts["refined_geometry"] += 1
        labels = tuple(label for label in supported_labels(shape, degrees, refined, LEAVES)
                       if any(h + c == 10 for h, c in zip(degrees, label, strict=True)))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    counts["local_labels"] += len(labels)
    for label in labels:
        lows = label + MARK_LOWS
        sums = shape.sums(lows)
        record = graph, daughters, 0, 0, label
        for maximum in shape.available(shape.global_options, sums):
            counts["local_root_labels"] += 1

            def row_filter(source, row):
                if source == -1:
                    return row.support == maximum.support
                return rank_allowed(source, adjacency[source].bit_count(), lows[source], row.order,
                                    row.support, root_order, root_support)

            status, _, _ = overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)
            if status:
                raise ValueError(f"Unexpected joint terminal profile {record}, root {root_support}, "
                                 f"maximum {maximum.support}")
    return counts


def scan_profile(spec):
    name, order, daughters, selected_marks, six, short = spec
    support = ROOT_W | mask(selected_marks)
    counts = Counter()
    seeds = []
    for graph, fixed in rooted_geometries(order, daughters, six, short, counts):
        maxima = top_check(graph, daughters, fixed, order, support, counts)
        if maxima:
            seeds.append((graph, daughters, fixed, order, support, maxima))
        if counts["rooted_graphs"] % 5000 == 0:
            print(name, counts["rooted_graphs"], "rooted graphs", flush=True)
    return name, counts, seeds


def exact_profile(item):
    name, seeds = item
    counts = Counter()
    for index, case in enumerate(seeds, 1):
        counts.update(exact_check(case))
        if index % 100 == 0:
            print(name, index, "of", len(seeds), "exact rooted graphs", flush=True)
    return name, counts


def replay(workers):
    top, exact, seeds = Counter(), Counter(), {}
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for name, counts, cases in pool.map(scan_profile, SPECS):
            if tuple(counts[stage] for stage in TOP_STAGES) != EXPECTED_TOP[name]:
                raise ValueError(f"Unexpected upper-label counts for {name}: {counts}")
            top.update(counts)
            seeds[name] = cases
            print(name, "top", dict(counts), flush=True)
        if tuple(top[stage] for stage in TOP_STAGES) != EXPECTED_TOP_TOTAL:
            raise ValueError(f"Unexpected upper-label total {top}")
        print("Upper-label totals", dict(top), flush=True)
        for name, counts in pool.map(exact_profile, seeds.items()):
            if tuple(counts[stage] for stage in EXACT_STAGES) != EXPECTED_EXACT[name]:
                raise ValueError(f"Unexpected exact counts for {name}: {counts}")
            exact.update(counts)
            print(name, "exact", dict(counts), flush=True)
    if tuple(exact[stage] for stage in EXACT_STAGES) != EXPECTED_EXACT_TOTAL:
        raise ValueError(f"Unexpected exact total {exact}")
    print("Exact totals", {stage: exact[stage] for stage in EXACT_STAGES}, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
