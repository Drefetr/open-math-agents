"""Replay two remaining pair-free one-isolate cases with five marks."""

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


SIZE = 9
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
LEAVES = tuple(range(SIZE, SIZE + 4))
DAUGHTERS = mask(LEAVES)
ISOLATE = MARKS ^ DAUGHTERS
MARK_LOWS = (8,) * 5
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(tuple(vertices(MARKS)), k))
                for k in (1, 3, 4, 5)}
LEAF_RANKS = {3: ((4, 12, 63, 6),), 4: ((1, 11, 49, 8), (3, 12, 63, 6))}


EXPECTED = {'211': {'top': {'geometry': 242621,
                 'possible_grade_ten': 242529,
                 'all_leaves': 7355,
                 'maximum': 7355,
                 'joint_top': 4025,
                 'maximum_roots': 9026},
         'clip': {'no_grade_ten': 1106, 'missing_leaf': 1807, 'no_maximum': 1103, 'survives': 9},
         'retained': (174, 189, 251, 418, 481, 496, 748, 914, 1349),
         'exact': {'geometry': 9, 'refined': 8, 'local': 9}},
 '1111': {'top': {'geometry': 123812,
                  'possible_grade_ten': 123677,
                  'all_leaves': 16638,
                  'maximum': 15683,
                  'joint_top': 5800,
                  'maximum_roots': 10149},
          'clip': {'no_grade_ten': 1473, 'no_maximum': 2241, 'missing_leaf': 2080, 'survives': 6},
          'retained': (1097, 3132, 4014, 5722, 5763, 5788),
          'exact': {'geometry': 6, 'refined': 4, 'local': 4}}}


def placements(graph, profile):
    symmetries = tuple(automorphisms(graph))
    seen = set()
    for group in combinations(range(SIZE), 3 if profile == "211" else 4):
        for double in group if profile == "211" else (None,):
            daughters = tuple(2 if i == double else int(i in group) for i in range(SIZE))
            if daughters in seen:
                continue
            seen.update(tuple(daughters[i] for i in perm) for perm in symmetries)
            yield daughters


def geometry_supports(graph):
    return tuple((r, tuple(vertices(r)), tuple(vertices(W ^ r))) for r in independent_masks(graph, W)
                 if r.bit_count() >= 3)


def support_labels(adj, caps, degrees, supports):
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for selected, inside, outside in supports:
        barred = 0
        for i in inside:
            barred |= adj[i] & DAUGHTERS
        deficit = sum(7 - caps[i] for i in inside)
        grade = sum(grades[i] for i in inside)
        yield selected, len(inside), outside, barred, deficit, grade


def maximum_rows(adj, parameters):
    for selected, width, outside, barred, deficit, grade in parameters:
        if deficit > 3:
            continue
        for k in (4, 5):
            maximum_deficit = 3 * k - 12 + barred.bit_count()
            if deficit > maximum_deficit:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred or grade - 5 * width < 30 - 4 * k + bool(marks & ISOLATE):
                    continue
                support = selected | marks
                shortage = sum(max(0, 2 - (adj[i] & support).bit_count()) for i in outside)
                allowance = maximum_deficit - deficit - shortage
                if allowance >= 0:
                    yield support, allowance


def leaf_cuts(adj, parameters):
    for selected, width, _, barred, deficit, grade in parameters:
        for count, order, floor, cap in LEAF_RANKS.get(width, ()):
            if width + deficit > cap or grade + 9 * count < floor:
                continue
            for marks in MARK_CHOICES[count]:
                if marks & barred:
                    continue
                total_grade = grade + 9 * count - bool(marks & ISOLATE)
                if total_grade < floor:
                    continue
                support = selected | marks
                crosses = tuple((adj[i] & support).bit_count() for i in vertices(FULL ^ support))
                excess = sum(max(0, q - 2) for q in crosses)
                shortage = sum(max(0, 2 - q) for q in crosses)
                yield support, order, total_grade, width + deficit + shortage, excess


def terminal_rows(adj, cuts, source, *, t_source=False):
    for support, order, grade, charge, excess in cuts:
        if support & (1 << source) or adj[source] & ~support:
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
        return (order, total) == (12, 7) and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adj, caps, maxima):
        self.maxima = frozenset(maxima)
        super().__init__(adj, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if required_rank(source, self.degrees[source], low, row.n, row.support))


def optimistic_geometry(graph, daughters, supports, stats):
    stats["geometry"] += 1
    adj = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        return None
    stats["possible_grade_ten"] += 1
    parameters = tuple(support_labels(adj, caps, degrees, supports))
    cuts = tuple(leaf_cuts(adj, parameters))
    leaves = {source: tuple(terminal_rows(adj, cuts, source)) for source in LEAVES}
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
        return graph, daughters, tuple(retained)
    return None


def optimistic_graph(task):
    graph, profile = task
    stats = Counter()
    supports = geometry_supports(graph)
    seeds = []
    for daughters in placements(graph, profile):
        record = optimistic_geometry(graph, daughters, supports, stats)
        if record:
            seeds.append(record)
    return stats, seeds


def clip(case):
    graph, daughters, maxima = case
    adjacency = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    supports = geometry_supports(graph)
    while True:
        parameters = tuple(support_labels(adjacency, caps, degrees, supports))
        cuts = tuple(leaf_cuts(adjacency, parameters))
        # A degree-three source retaining c=7 must have a T XII at these
        # labels, because lowering labels elsewhere only makes its row harder.
        remove = frozenset(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                           if (h, c) == (3, 7) and not any(terminal_rows(adjacency, cuts, i, t_source=True)))
        if not remove:
            break
        caps = tuple(6 if i in remove else c for i, c in enumerate(caps))
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        return "no_grade_ten"
    allowed_maxima = frozenset(maxima)
    if not any(support in allowed_maxima for support, _ in maximum_rows(adjacency, parameters)):
        return "no_maximum"
    if any(not any(terminal_rows(adjacency, cuts, source)) for source in LEAVES):
        return "missing_leaf"
    return "survives"


def exact_geometry(case):
    graph, daughters, maxima = case
    stats = Counter(geometry=1)
    adj = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adj[:SIZE])
    caps = tuple(min(7, 10 - h) for h in degrees)
    shape = Projection(adj, caps, maxima)
    sources = (*LEAVES, 13)
    ranges = tuple(tuple(range(max(0, 6 - h), c + 1)) for h, c in zip(degrees, caps, strict=True))
    domains = tight_domains(shape, ranges, MARK_LOWS, sources)
    labels = ()
    if domains and any(h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)):
        stats["refined"] += 1
        labels = tuple(label for label in supported_labels(shape, degrees, domains, sources)
                       if any(h + c == 10 for h, c in zip(degrees, label, strict=True)))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    stats["local"] += len(labels)
    for label in labels:
        record = graph, daughters, 0, 1, label
        lows = label + MARK_LOWS

        def row_filter(source, row):
            if source == -1:
                return row.support in maxima
            return required_rank(source, adj[source].bit_count(), lows[source], row.order, row.support)

        if overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
            raise ValueError(f"Unexpected joint terminal rows for {record}")
    return stats


def check_profile(profile, atlas, pool):
    expected = EXPECTED[profile]
    top = Counter()
    seeds = []
    tasks = ((graph, profile) for graph in atlas)
    for i, (stats, records) in enumerate(pool.map(optimistic_graph, tasks, chunksize=2), 1):
        top.update(stats)
        seeds.extend(records)
        if i % 400 == 0:
            print(f"{profile}: scanned {i} of {len(atlas)} atlas graphs", flush=True)
    if top != expected["top"] or len(seeds) != expected["top"]["joint_top"]:
        raise ValueError(f"Unexpected upper counts for {profile}: {dict(top)}")
    print(f"{profile}: optimistic census {dict(top)}", flush=True)
    clipped = Counter()
    retained = []
    for i, case in enumerate(seeds):
        result = clip(case)
        clipped[result] += 1
        if result == "survives":
            retained.append(i)
    if clipped != expected["clip"] or tuple(retained) != expected["retained"]:
        raise ValueError(f"Unexpected T propagation for {profile}: {dict(clipped)}, {retained}")
    print(f"{profile}: T propagation {dict(clipped)}", flush=True)
    exact = Counter()
    for stats in pool.map(exact_geometry, (seeds[i] for i in retained), chunksize=2):
        exact.update(stats)
    if exact != expected["exact"]:
        raise ValueError(f"Unexpected exact census for {profile}: {dict(exact)}")
    print(f"{profile}: exact census {dict(exact)}, zero joint", flush=True)


def replay(profiles, workers):
    atlas = triangle_free_atlas(SIZE)
    if len(atlas) != 1897:
        raise ValueError(f"Unexpected atlas size: {len(atlas)}")
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for profile in profiles:
            check_profile(profile, atlas, pool)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("211", "1111"), help="Check one profile; the default checks both.")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    replay((args.profile,) if args.profile else ("211", "1111"), args.workers)
