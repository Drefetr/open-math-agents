"""Replay rooted XI and XII for a double mate and three singleton mates."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement, islice, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenFiveSpokesTripleMate import (
    GOOD_TYPES, LEAVES, MARK_LOWS, MARKS, support_parameters,
)
from Order67FourteenHighMaxTenFiveSpokesTwoTwoOne import (
    Projection, caps_for, rank_allowed, top_check, upper_rows,
)
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask


XI_ONE = (2, 1, 0, 0, 1, 1, 0, 0, 0)
XI_BOTH = (2, 1, 1, 0, 1, 0, 0, 0, 0)
XII = (2, 0, 0, 0, 1, 1, 1, 0, 0)
ROOT_W = 15
ROOT_SOURCE = 9
SPECS = (
    ("XI_one", 11, XI_ONE, (12,), None, None),
    ("XI_both_short_B", 11, XI_BOTH, (13,), None, 4),
    ("XI_both_short_unattached", 11, XI_BOTH, (13,), None, 5),
    ("XI_both_D_A", 11, XI_BOTH, (13,), 0, None),
    ("XI_both_D_singleton", 11, XI_BOTH, (13,), 1, None),
    ("XI_both_D_unattached", 11, XI_BOTH, (13,), 3, None),
    ("XII_all_c7", 12, XII, (11, 12, 13), None, None),
    ("XII_A_c6", 12, XII, (11, 12, 13), 0, None),
    ("XII_unattached_c6", 12, XII, (11, 12, 13), 1, None),
)
TOP_STAGES = ("margins", "labeled_cuts", "rooted_cuts", "labeled_graphs", "rooted_graphs",
              "grade_ten_possible", "top_maximum", "top_maximum_roots", "top_leaf", "top_T",
              "top_family", "top_family_roots")
EXPECTED_TOP = {
    "XI_one": (1, 136, 17, 336, 232, 232, 232, 1070, 198, 9, 2, 6),
    "XI_both_short_B": (1, 48, 2, 78, 53, 53, 53, 343, 45, 7, 6, 15),
    "XI_both_short_unattached": (1, 117, 14, 592, 442, 442, 440, 2159, 407, 73, 27, 72),
    "XI_both_D_A": (1, 234, 9, 288, 162, 162, 158, 818, 140, 19, 12, 23),
    "XI_both_D_singleton": (1, 136, 10, 192, 116, 116, 115, 674, 104, 12, 7, 17),
    "XI_both_D_unattached": (1, 78, 4, 36, 22, 22, 22, 153, 15, 0, 0, 0),
    "XII_all_c7": (132, 3758, 773, 30044, 23704, 23700, 23700, 93566, 13241, 1643, 358, 482),
    "XII_A_c6": (68, 4990, 732, 17967, 12954, 12950, 12950, 43155, 7103, 1382, 313, 403),
    "XII_unattached_c6": (100, 3371, 847, 14653, 10815, 10811, 10811, 26454, 6163, 1181, 327, 401),
}
EXPECTED_TOP_TOTAL = (306, 12868, 2408, 64186, 48500, 48488, 48481, 168392, 27416, 4326, 1052, 1419)
EXACT_STAGES = ("exact_geometry", "exact_roots", "refined_geometry", "local_labels",
                "local_root_labels", "joint", "coverage")
EXPECTED_EXACT = {
    "XI_one": (2, 6, 0, 0, 0, 0, 0),
    "XI_both_short_B": (6, 15, 0, 0, 0, 0, 0),
    "XI_both_short_unattached": (27, 72, 3, 3, 8, 0, 0),
    "XI_both_D_A": (12, 23, 0, 0, 0, 0, 0),
    "XI_both_D_singleton": (7, 17, 0, 0, 0, 0, 0),
    "XI_both_D_unattached": (0, 0, 0, 0, 0, 0, 0),
    "XII_all_c7": (358, 482, 54, 87, 126, 2, 0),
    "XII_A_c6": (313, 403, 10, 12, 14, 2, 0),
    "XII_unattached_c6": (327, 401, 11, 14, 15, 0, 0),
}
EXPECTED_EXACT_TOTAL = (1052, 1419, 78, 116, 163, 4, 0)
EXPECTED_AUDIT = {"graphs": 72, "maximum_rows": 450, "terminal_rows": 733}
EXPECTED_JOINT_GRAPH = (0, 48, 448, 448, 130, 258, 12, 28, 44)
EXPECTED_REJECTIONS = {(7, 8130, 53), (7, 15886, 53), (6, 8130, 45), (6, 15886, 45)}


def xii_margins(daughters, fixed):
    deficit = sum(7 - c for c in fixed)
    by_total = defaultdict(list)
    for mates in combinations_with_replacement(range(5), 3):
        for unattached in combinations_with_replacement(range(1, 5), 2):
            shortage = sum(max(0, 1 - q) for q in mates) + sum(max(0, 2 - q) for q in unattached)
            if deficit + shortage <= 1:
                columns = (*mates, *unattached)
                by_total[sum(columns)].append(columns)
    bounds = tuple(10 - c - daughters[i] for i, c in enumerate(fixed))
    for rows in product(*(range(bound + 1) for bound in bounds)):
        if any(rows[i] > rows[j] for i in range(1, 4) for j in range(i + 1, 4)
               if fixed[i] == fixed[j]):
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
    fixed = tuple(7 - (i == six) for i in range(4))
    # In XI the omitted mate B contributes the one selected marked peer.
    colors = tuple((d, i < 4, i == 0, i == six, order == 11 and i == 4)
                   for i, d in enumerate(daughters))
    margins = xi_margins(daughters, six, short) if order == 11 else xii_margins(daughters, fixed)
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
                yield graph, fixed


def audit(sample):
    counts = Counter()
    for name, order, daughters, marks, six, short in SPECS:
        root = ROOT_W | mask(marks)
        for graph, fixed in islice(rooted_geometries(order, daughters, six, short, Counter()), sample):
            degrees, caps = caps_for(graph, daughters, fixed)
            adjacency, maxima, cuts = support_parameters(graph, daughters, caps)
            lows = caps + MARK_LOWS
            forced_t = tuple(i for i in range(4) if (degrees[i], caps[i]) == (3, 7))
            shape = HighProjection(adjacency, 13, isolate_count=0, upper_lows=lows)
            sums = shape.sums(lows)
            generic_maxima = {row.support: row.low_excess for row in rows_for(shape, -1, lows, sums)
                              if (row.support & MARKS).bit_count() >= 4}
            if dict(maxima) != generic_maxima:
                raise ValueError(f"Maximum row disagreement at {name}, {graph}")
            domains = upper_rows(adjacency, cuts, forced_t, order, root)
            for source, rows in domains.items():
                high = adjacency[source].bit_count()
                generic_rows = {(row.support, row.order, row.low_excess, row.slots)
                                for row in rows_for(shape, source, lows, sums)
                                if rank_allowed(source, high, lows[source], row.order, row.support, order, root)}
                if {(s, n, excess, slots) for s, n, _, excess, slots in rows} != generic_rows:
                    raise ValueError(f"Terminal row disagreement at {name}, {graph}, source {source}")
                counts["terminal_rows"] += len(generic_rows)
            shortage = sum(max(0, 2 - (adjacency[i] & root).bit_count()) for i in range(4, 9))
            allowance = 1 - sum(7 - c for c in fixed) - shortage if order == 12 else 0
            expected_root = (root, order, 5 if order == 12 else 6, allowance, 3 if order == 12 else 2)
            if domains[ROOT_SOURCE] != (expected_root,):
                raise ValueError(f"Rooted allowance disagreement at {name}, {graph}, {domains[ROOT_SOURCE]}")
            counts["graphs"] += 1
            counts["maximum_rows"] += len(maxima)
            HighProjection.patterns.cache_clear()
    if sample == 8 and counts != EXPECTED_AUDIT:
        raise ValueError(f"Unexpected generic projection comparison counts {counts}")
    print("Generic projection comparison", dict(counts), flush=True)


def exact_check(case):
    graph, daughters, fixed, order, root, maxima = case
    counts = Counter(exact_geometry=1, exact_roots=len(maxima))
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees, caps = caps_for(graph, daughters, fixed)
    shape = Projection(adjacency, caps, order, root, maxima)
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
    joint = []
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
                                    row.support, order, root)

            status, _, _ = overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)
            if status:
                counts["joint"] += 1
                covered, required, _ = overlap_search(record, coverage=True, row_filter=row_filter,
                                                      low_good_types=GOOD_TYPES)
                counts["coverage"] += covered
                if covered:
                    raise ValueError(f"Unexpected common-low coverage at {record}, maximum {maximum.support}")
                joint.append((record, order, root, maximum.support, covered, required))
    return counts, joint


def scan_profile(spec):
    name, order, daughters, marks, six, short = spec
    root = ROOT_W | mask(marks)
    counts, seeds = Counter(), []
    for graph, fixed in rooted_geometries(order, daughters, six, short, counts):
        maxima = top_check(graph, daughters, fixed, order, root, counts)
        if maxima:
            seeds.append((graph, daughters, fixed, order, root, maxima))
        if counts["rooted_graphs"] % 10000 == 0:
            print(name, counts["rooted_graphs"], "rooted graphs", counts["top_family"], "joint top graphs", flush=True)
    return name, counts, seeds


def exact_profile(item):
    name, seeds = item
    counts, joint = Counter(), []
    for index, case in enumerate(seeds, 1):
        stats, records = exact_check(case)
        counts.update(stats)
        joint.extend(records)
        if index % 100 == 0:
            print(name, index, "of", len(seeds), "exact graphs", dict(counts), flush=True)
    return name, counts, joint


def replay(workers):
    top, exact, seeds, joint = Counter(), Counter(), {}, []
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
        for name, counts, records in pool.map(exact_profile, seeds.items()):
            if tuple(counts[stage] for stage in EXACT_STAGES) != EXPECTED_EXACT[name]:
                raise ValueError(f"Unexpected exact counts for {name}: {counts}")
            exact.update(counts)
            joint.extend(records)
            print(name, "exact", dict(counts), flush=True)
    if tuple(exact[stage] for stage in EXACT_STAGES) != EXPECTED_EXACT_TOTAL:
        raise ValueError(f"Unexpected exact totals {exact}")
    rejected = set()
    for record, order, root, maximum, covered, required in joint:
        graph, daughters, pairs, isolates, label = record
        if (graph, daughters, pairs, isolates, order, root, covered) != (
            EXPECTED_JOINT_GRAPH, XII, 0, 0, 12, 14351, False,
        ) or label[1:] != (7,) * 8:
            raise ValueError(f"Unexpected joint record {record}, maximum {maximum}")
        rejected.add((label[0], maximum, required))
        print("Coverage rejected", label, maximum, required, flush=True)
    if rejected != EXPECTED_REJECTIONS:
        raise ValueError(f"Unexpected common-low rejections {rejected}")
    print("Exact totals", {stage: exact[stage] for stage in EXACT_STAGES}, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--audit", action="store_true", help="compare a sample of upper rows with generic ranks")
    args = parser.parse_args()
    if args.audit:
        audit(8)
    else:
        replay(args.workers)
