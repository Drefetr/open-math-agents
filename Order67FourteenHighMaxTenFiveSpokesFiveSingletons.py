"""Replay five distinct singleton mates at order 67 and maximum bare grade ten."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations
from random import Random

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenSixSpokesTwoIsolates import automorphisms
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import mask, triangle_free_atlas
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 9
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
LEAVES = tuple(range(SIZE, 14))
MARK_LOWS = (8,) * 5
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(LEAVES, k)) for k in (1, 3, 4, 5)}
RANKS = {
    2: ((5, 12, 65, 6),),
    3: ((4, 12, 63, 6),),
    4: ((1, 11, 49, 8), (3, 12, 63, 6)),
}
EXPECTED_TOP = {'geometry': 123812,
 'possible_grade_ten': 123718,
 'all_leaves': 16232,
 'maximum': 9559,
 'joint_top': 2254,
 'maximum_roots': 3329,
 'max_w2': 21}
EXPECTED_CLIP = {'no_grade_ten': 761, 'no_maximum': 824, 'missing_leaf': 646, 'survives': 23}
EXPECTED_SURVIVORS = (152, 375, 622, 624, 626, 627, 699, 1023, 1070, 1367, 1435, 1511, 1527, 1562, 1572, 1583, 1621, 1718, 1734, 1766, 1945, 2151, 2237)
EXPECTED_EXACT = {'geometry': 23, 'refined': 16, 'local': 27}
EXPECTED_LOCAL = ((152, 2),
 (375, 2),
 (624, 4),
 (1023, 1),
 (1070, 2),
 (1367, 1),
 (1511, 3),
 (1527, 2),
 (1562, 1),
 (1583, 2),
 (1621, 2),
 (1718, 1),
 (1734, 1),
 (1945, 1),
 (2151, 1),
 (2237, 1))


def placements(graph):
    symmetries = tuple(automorphisms(graph))
    seen = set()
    for group in combinations(range(SIZE), 5):
        daughters = tuple(int(i in group) for i in range(SIZE))
        if daughters in seen:
            continue
        seen.update(tuple(daughters[i] for i in perm) for perm in symmetries)
        yield daughters


@cache
def geometry_supports(graph):
    return tuple((r, tuple(vertices(r)), tuple(vertices(W ^ r))) for r in independent_masks(graph, W)
                 if r.bit_count() >= 2)


def support_labels(adjacency, caps, degrees, supports):
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for selected, inside, outside in supports:
        barred = 0
        for i in inside:
            barred |= adjacency[i] & MARKS
        deficit = sum(7 - caps[i] for i in inside)
        grade = sum(grades[i] for i in inside)
        yield selected, len(inside), outside, barred, deficit, grade


def maximum_rows(adjacency, parameters):
    for selected, width, outside, barred, deficit, grade in parameters:
        if deficit > 3:
            continue
        for k in (4, 5):
            maximum_deficit = 3 * k - 12 + barred.bit_count()
            if deficit > maximum_deficit or grade - 5 * width < 30 - 4 * k:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                support = selected | marks
                shortage = sum(max(0, 2 - (adjacency[i] & support).bit_count()) for i in outside)
                allowance = maximum_deficit - deficit - shortage
                if allowance >= 0:
                    yield support, allowance


def terminal_cuts(adjacency, parameters):
    for selected, width, _, barred, deficit, grade in parameters:
        for count, order, floor, cap in RANKS.get(width, ()):
            total_grade = grade + 9 * count
            if width + deficit > cap or total_grade < floor:
                continue
            for marks in MARK_CHOICES[count]:
                if marks & barred:
                    continue
                support = selected | marks
                crosses = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                excess = sum(max(0, q - 2) for q in crosses)
                shortage = sum(max(0, 2 - q) for q in crosses)
                yield support, order, total_grade, width + deficit + shortage, excess


def terminal_rows(adjacency, cuts, source, *, t_source=False):
    for support, order, grade, charge, excess in cuts:
        if support & (1 << source) or adjacency[source] & ~support:
            continue
        if t_source:
            if order != 12 or charge > 6:
                continue
            allowance, slots, retained = grade - 65 - (excess - 1), 2, 5
        else:
            if charge > (9 if order == 11 else 7):
                continue
            allowance = grade - (49 if order == 11 else 63) - excess
            slots, retained = (2, 6) if order == 11 else (3, 5)
        if allowance >= 0:
            yield support, order, retained, allowance, slots


def required_rank(source, high, low, order, support):
    width, total = (support & W).bit_count(), support.bit_count()
    if source in LEAVES:
        return (order, total, width) == (11, 5, 4) or (order, total) == (12, 7) and width in (3, 4)
    if source < SIZE and (high, low) == (3, 7):
        return (order, total) == (12, 7) and width in (2, 3, 4)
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


def audit_options(adjacency, caps, degrees, maxima, cuts):
    candidates = (s for s in independent_masks(adjacency, FULL) if (s & MARKS).bit_count() >= 4)
    shape = Projection(adjacency, caps, candidates)
    lows = caps + MARK_LOWS
    sums = shape.sums(lows)
    other = {(row.support, row.low_excess) for row in rows_for(shape, -1, lows, sums)}
    if set(maxima) != other:
        raise ValueError(("maximum", set(maxima) - other, other - set(maxima)))
    forced_t = tuple(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7))
    count = Counter()
    for source in (*LEAVES, *forced_t):
        other = {(r.support, r.order, r.low_excess, r.slots) for r in rows_for(shape, source, lows, sums)}
        actual = {(s, n, e, slots) for s, n, _, e, slots in terminal_rows(adjacency, cuts, source,
                                                                       t_source=source < SIZE)}
        if actual != other:
            raise ValueError(("terminal", source, actual - other, other - actual))
        if source in forced_t:
            count.update(f"T{(s & W).bit_count()}" for s, _, _, _ in actual)
        else:
            count.update(f"leaf{n}" for _, n, _, _ in actual)
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    return count


def top_geometry(graph, daughters, stats, *, audit=False):
    stats["geometry"] += 1
    adj = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    if not audit and not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        return None
    stats["possible_grade_ten"] += 1
    parameters = tuple(support_labels(adj, caps, degrees, geometry_supports(graph)))
    cuts = tuple(terminal_cuts(adj, parameters))
    leaves = {source: tuple(terminal_rows(adj, cuts, source)) for source in LEAVES}
    if audit:
        stats.update(audit_options(adj, caps, degrees, tuple(maximum_rows(adj, parameters)), cuts))
    if not all(leaves.values()):
        return None
    stats["all_leaves"] += 1
    maxima = tuple(maximum_rows(adj, parameters))
    if not maxima:
        return None
    stats["maximum"] += 1
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    retained = []
    for maximum, allowance in maxima:
        restricted = {i: tuple(row for row in rows if not maximum & (1 << i)
                               or (row[0] & maximum & good).bit_count() <= allowance + row[4])
                      for i, rows in leaves.items()}
        if has_high_family(restricted, good):
            retained.append(maximum)
    if retained:
        stats["joint_top"] += 1
        stats["maximum_roots"] += len(retained)
        stats["max_w2"] += sum((s & W).bit_count() == 2 for s in retained)
        return graph, daughters, tuple(retained)
    return None


def top_graph(graph):
    stats = Counter()
    seeds = [seed for daughters in placements(graph) if (seed := top_geometry(graph, daughters, stats)) is not None]
    return stats, seeds


def clip(case):
    graph, daughters, maxima = case
    adj = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    supports = geometry_supports(graph)
    while True:
        parameters = tuple(support_labels(adj, caps, degrees, supports))
        cuts = tuple(terminal_cuts(adj, parameters))
        # If an h=3 source has no T row at these caps, it cannot have c=7.
        # All row thresholds are lower bounds on selected low-label sums.
        remove = frozenset(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                           if (h, c) == (3, 7) and not any(terminal_rows(adj, cuts, i, t_source=True)))
        if not remove:
            break
        caps = tuple(6 if i in remove else c for i, c in enumerate(caps))
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        return "no_grade_ten"
    allowed_maxima = frozenset(maxima)
    if not any(support in allowed_maxima for support, _ in maximum_rows(adj, parameters)):
        return "no_maximum"
    if any(not any(terminal_rows(adj, cuts, source)) for source in LEAVES):
        return "missing_leaf"
    return "survives"


def exact_geometry(case):
    graph, daughters, maxima = case
    stats = Counter(geometry=1)
    adj = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    shape = Projection(adj, caps, maxima)
    ranges = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    domains = tight_domains(shape, ranges, MARK_LOWS, LEAVES)
    labels = ()
    if domains and any(h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)):
        stats["refined"] += 1
        labels = tuple(label for label in supported_labels(shape, degrees, domains, LEAVES)
                       if any(h + c == 10 for h, c in zip(degrees, label, strict=True)))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    stats["local"] += len(labels)
    for label in labels:
        record = graph, daughters, 0, 0, label
        lows = label + MARK_LOWS

        def row_filter(source, row):
            if source == -1:
                return row.support in maxima
            return required_rank(source, adj[source].bit_count(), lows[source], row.order, row.support)

        if overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
            raise ValueError(f"Unexpected joint source family for {record}")
    return stats, len(labels)


def audit():
    def build(edges):
        graph = [0] * SIZE
        for first, second in edges:
            graph[first] |= 1 << second
            graph[second] |= 1 << first
        return tuple(graph)

    counts = Counter()
    rng = Random(6750)
    for i in range(48):
        graph = build((a, b) for a in range(4) for b in range(4, SIZE)
                      if rng.random() < (1 + i % 7) / 8)
        selected = frozenset(rng.sample(range(SIZE), 5))
        daughters = tuple(int(v in selected) for v in range(SIZE))
        top_geometry(graph, daughters, counts, audit=True)
    targeted_edges = (
        ((5, 0), (5, 1), (5, 2), (5, 7), (6, 0), (6, 3), (6, 4), (6, 8)),
        ((0, 3), (0, 6), (1, 3), (1, 7), (2, 4), (2, 8), (5, 6), (5, 7), (5, 8)),
        ((1, 0), (1, 7), (2, 0), (2, 8), (5, 3), (5, 7), (6, 4), (6, 8)),
    )
    for edges in targeted_edges:
        top_geometry(build(edges), (1,) * 5 + (0,) * 4, counts, audit=True)
    for kind in ("T2", "T3", "T4", "leaf11", "leaf12"):
        if not counts[kind]:
            raise ValueError(f"The audit did not exercise {kind}")
    print(f"Verified direct rank row sets against HighProjection: {dict(counts)}", flush=True)


def replay(workers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 1897:
        raise ValueError(f"Unexpected nine-nonmark atlas size {len(atlas)}")
    top = Counter()
    seeds = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, (counts, records) in enumerate(pool.map(top_graph, atlas, chunksize=2), 1):
            top.update(counts)
            seeds.extend(records)
            if index % 400 == 0:
                print(f"Scanned {index} of {len(atlas)} atlas graphs", flush=True)
        if top != EXPECTED_TOP or len(seeds) != EXPECTED_TOP["joint_top"]:
            raise ValueError(f"Unexpected upper census: {dict(top)}")
        print(f"Optimistic census: {dict(top)}", flush=True)
        clipped = Counter()
        retained = []
        for index, case in enumerate(seeds):
            result = clip(case)
            clipped[result] += 1
            if result == "survives":
                retained.append(index)
        if clipped != EXPECTED_CLIP or tuple(retained) != EXPECTED_SURVIVORS:
            raise ValueError(f"Unexpected T propagation: {dict(clipped)}, {retained}")
        print(f"T propagation: {dict(clipped)}", flush=True)
        exact = Counter()
        local = []
        for index, (stats, labels) in zip(retained, pool.map(
            exact_geometry, (seeds[i] for i in retained), chunksize=2
        ), strict=True):
            exact.update(stats)
            if labels:
                local.append((index, labels))
    if exact != EXPECTED_EXACT or tuple(local) != EXPECTED_LOCAL:
        raise ValueError(f"Unexpected exact census: {dict(exact)}, {local}")
    print(f"Exact census: {dict(exact)}, zero joint", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--audit", action="store_true", help="Audit direct upper row formulas against the generic rank.")
    args = parser.parse_args()
    if args.audit:
        audit()
    else:
        replay(args.workers)
