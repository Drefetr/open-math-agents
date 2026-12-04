"""Replay the last seven-mark case, with all leaves attached and no (10,7) high."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from math import prod

from Order67FourteenHighMaxTenElevenEightSpokes import (
    allowed_geometries,
    basic_options,
    explicit_adjacency,
    tight_domains,
)
from Order67FourteenHighMaxTenNineEightSpokes import chunks
from Order67FourteenHighMaxTenSevenSpokesManyT import full_xii_options
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


NONMARKS = (1 << 7) - 1
MARK_LOWS = (8,) * 7
EXPECTED_COUNTS = {
    "attached": 61883,
    "daughter_cap": 39627,
    "optimistic_leaves": 1235,
    "optimistic_joint": 209,
    "optimistic_maximum": 193,
    "roots": 305,
    "refined": 97,
    "labels": 484608,
    "local": 336,
}
EXPECTED_JOINT = (
    ((0, 0, 64, 48, 72, 72, 52), (2, 2, 1, 0, 0, 1, 1), (7, 7, 7, 7, 6, 6, 6)),
    ((0, 0, 64, 48, 72, 72, 52), (2, 2, 1, 0, 0, 1, 1), (7, 7, 7, 7, 7, 6, 6)),
    ((0, 0, 64, 48, 72, 72, 52), (2, 2, 2, 0, 0, 0, 1), (7, 7, 6, 7, 6, 7, 6)),
    ((0, 0, 64, 48, 72, 72, 52), (2, 2, 2, 0, 0, 0, 1), (7, 7, 6, 7, 7, 6, 6)),
    ((0, 0, 64, 48, 72, 72, 52), (2, 2, 2, 0, 0, 0, 1), (7, 7, 6, 7, 7, 7, 6)),
    ((0, 32, 64, 48, 72, 74, 52), (2, 1, 2, 1, 0, 1, 0), (7, 7, 6, 6, 7, 6, 6)),
    ((0, 32, 64, 48, 72, 74, 52), (2, 2, 2, 0, 0, 0, 1), (7, 6, 6, 7, 7, 6, 6)),
    ((8, 16, 32, 65, 66, 68, 56), (1, 1, 1, 0, 2, 2, 0), (7, 7, 7, 7, 6, 6, 6)),
)


def possible_leaves(graph, daughters, caps):
    """Test the smallest high shortage at every occupied mate."""
    mates = sum(1 << i for i in range(7) if daughters[i])
    supported = 0
    for support in independent_masks(graph, NONMARKS):
        width = support.bit_count()
        if not 1 <= width <= 3 or not support & mates & ~supported:
            continue
        chosen = tuple(vertices(support))
        attached = sum(daughters[i] for i in chosen)
        if not 1 <= attached <= width:
            continue
        shortage = free_removals = 0
        for i in vertices(NONMARKS ^ support):
            crossings = daughters[i] + (graph[i] & support).bit_count()
            shortage += max(0, 2 - crossings)
            free_removals += min(daughters[i], max(0, crossings - 2))
        shortage += max(0, width - attached - free_removals)
        deficit = sum(8 - caps[i] for i in chosen)
        if deficit + 2 * width - attached - 1 + shortage <= 6:
            supported |= support
            if supported & mates == mates:
                return True
    return False


def attached_row(source, row):
    return source < 7 or (row.order == 12 and row.support.bit_count() == 7)


class LeafProjection(HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is not None and source >= 7:
            return tuple(row for row in options if row.n == 12 and row.support.bit_count() == 7)
        return options


def thresholds(groups, nonmark_count):
    """Keep the weakest low-label inequality for each nonmark support."""
    nonmarks = (1 << nonmark_count) - 1
    best = {}
    for group in groups:
        for row in group:
            support = row.support & nonmarks
            need = row.required - 8 * (row.support >> nonmark_count).bit_count()
            best[support] = min(need, best.get(support, need))
    return tuple(sorted(best.items(), key=lambda item: (item[1], item[0])))


def supported_labels(shape, degrees, domains, leaf_representatives):
    nonmark_count = len(domains)
    fixed = [thresholds((shape.global_options,), nonmark_count)]
    if shape.isolate_count:
        fixed.append(thresholds((shape.isolated_options,), nonmark_count))
    fixed.extend(thresholds((shape.patterns(i, 8),), nonmark_count)
                 for i in leaf_representatives)
    exact = tuple(
        {
            c: None if h + c == 6 else thresholds((shape.patterns(i, c),), nonmark_count)
            for c in domain
        }
        for i, (h, domain) in enumerate(zip(degrees, domains, strict=True))
    )
    current = [
        None if None in options.values() else thresholds(
            (shape.patterns(i, c) for c in options), nonmark_count
        )
        for i, options in enumerate(exact)
    ]
    order = sorted(
        (i for i, domain in enumerate(domains) if len(domain) > 1),
        key=lambda i: (-len(domains[i]), i),
    )
    lows = [max(domain) for domain in domains]

    # An optimistic threshold only merges supports from the corresponding
    # exact options. None disables the test and contributes no support.
    supports = {support for options in fixed for support, _ in options}
    for by_low in exact:
        for options in by_low.values():
            if options is not None:
                supports.update(support for support, _ in options)
    sums = [0] * (1 << nonmark_count)
    affected = [[] for _ in domains]
    for support in supports:
        for v in vertices(support):
            sums[support] += lows[v]
            affected[v].append(support)

    def set_low(v, low):
        delta = low - lows[v]
        if delta:
            for support in affected[v]:
                sums[support] += delta
            lows[v] = low

    def visit(depth):
        if any(options is not None and not any(sums[s] >= need for s, need in options)
               for options in (*fixed, *current)):
            return
        if depth == len(order):
            yield tuple(lows)
            return
        i = order[depth]
        optimistic = current[i]
        old_low = lows[i]
        for c in domains[i]:
            set_low(i, c)
            current[i] = exact[i][c]
            yield from visit(depth + 1)
        current[i] = optimistic
        set_low(i, old_low)

    yield from visit(0)


def local_labels(graph, daughters, degrees, caps, shape, counts):
    top = caps + MARK_LOWS
    representatives = tuple(7 + sum(daughters[:i]) for i, d in enumerate(daughters) if d)
    if basic_options(shape, shape.sums(top), representatives) < 3:
        return
    counts["optimistic_maximum"] += 1
    for root, (h, c) in enumerate(zip(degrees, caps, strict=True)):
        if h + c != 10:
            continue
        counts["roots"] += 1
        domains = tuple(
            (caps[i],) if i == root else tuple(range(max(0, 6 - degree), caps[i] + 1))
            for i, degree in enumerate(degrees)
        )
        domains = tight_domains(shape, domains, MARK_LOWS, representatives)
        if not domains:
            continue
        counts["refined"] += 1
        counts["labels"] += prod(map(len, domains))
        for lows in supported_labels(shape, degrees, domains, representatives):
            counts["local"] += 1
            yield graph, daughters, 0, 0, lows


def rank_batch(geometries):
    counts = Counter()
    labels = set()
    for graph, daughters, _, _, degrees in geometries:
        counts["attached"] += 1
        if max(daughters) > 3:
            continue
        counts["daughter_cap"] += 1
        caps = tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees)
        if not possible_leaves(graph, daughters, caps):
            continue
        counts["optimistic_leaves"] += 1
        adjacency = explicit_adjacency(graph, daughters, 0)
        top = caps + MARK_LOWS
        domains = {
            i: tuple((support, 12, 5, excess, 3) for support, excess in
                     full_xii_options(adjacency, top, i, (1, 2, 3), 63))
            for i in range(7, 14)
        }
        if not has_high_family(domains, NONMARKS << 7):
            continue
        counts["optimistic_joint"] += 1
        shape = LeafProjection(adjacency, 13, isolate_count=0, upper_lows=top)
        labels.update(local_labels(graph, daughters, degrees, caps, shape, counts))
        LeafProjection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()
    return dict(counts), labels


def family_case(task):
    case, coverage = task
    accepted, required, _ = overlap_search(
        case, coverage=coverage, row_filter=attached_row, low_good_types=((9, 7), (10, 6))
    )
    return case, accepted, required


def replay(workers):
    counts = Counter()
    labels = set()
    geometries = (g for g in allowed_geometries(7) if g[2] == g[3] == 0)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, rows in pool.map(rank_batch, chunks(geometries, 64)):
            counts.update(stats)
            labels.update(rows)
        if dict(counts) != EXPECTED_COUNTS or len(labels) != 273:
            raise ValueError(f"Unexpected rank census: {counts}, {len(labels)} distinct")
        print("rank:", dict(counts), "distinct:", len(labels), flush=True)
        joint = tuple(
            case for case, accepted, _ in
            pool.map(family_case, ((case, False) for case in sorted(labels)), chunksize=4)
            if accepted
        )
        if tuple((g, d, c) for g, d, _, _, c in joint) != EXPECTED_JOINT:
            raise ValueError(f"Unexpected directed overlap survivors: {joint}")
        print("joint:", len(joint), flush=True)
        for case, accepted, required in pool.map(family_case, ((case, True) for case in joint)):
            if accepted:
                raise ValueError(f"Unexpected common-low survivor: {case}")
            print("coverage excluded:", (case[0], case[1], case[4]), "required pairs:", required, flush=True)
        print("common-low survivors: 0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    replay(parser.parse_args().workers)
