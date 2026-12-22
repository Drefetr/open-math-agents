"""Replay four marks with one isolate and three distinct daughter mates."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, combinations_with_replacement

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


SIZE = 10
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
ISOLATES = 1 << 13
DAUGHTERS = MARKS ^ ISOLATES
LEAVES = tuple(vertices(DAUGHTERS))
MARK_LOWS = (8,) * 4
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(tuple(vertices(MARKS)), k))
                for k in (1, 2, 3, 4)}
RANKS = {3: ((4, 12, 65, 6),), 4: ((1, 11, 49, 8), (3, 12, 63, 6)), 5: ((2, 12, 63, 6),)}


T, D, R, P, E, L = (3, 7), (4, 6), (2, 7), (3, 6), (5, 5), (1, 7)
EXPECTED_CUTS = {'no-t': {'no_t_labeled_cuts': 10053,
          'no_t_cut_classes': 205,
          'no_t_completions': 28931,
          'no_t_geometry': 13989},
 't': {'t3_labeled_cuts': 333,
       't3_cut_classes': 7,
       't3_completions': 824,
       't3_geometry': 144,
       't4_omit_isolate_labeled_cuts': 26878,
       't4_omit_isolate_cut_classes': 300,
       't4_omit_isolate_completions': 10946,
       't4_omit_isolate_geometry': 7135,
       't4_covered_labeled_cuts': 48514,
       't4_covered_cut_classes': 1140,
       't4_covered_completions': 41905,
       't4_covered_geometry': 30233,
       't4_uncovered_labeled_cuts': 10581,
       't4_uncovered_cut_classes': 179,
       't4_uncovered_completions': 5036,
       't4_uncovered_geometry': 3837}}
EXPECTED_TOP = {'no-t': {'geometry': 13989, 'initial_maximum': 3572, 'missing_leaf': 3567, 'no_top_family': 5},
 't': {'geometry': 41349,
       'initial_maximum': 35350,
       'missing_leaf': 9,
       'lost_maximum': 87,
       'missing_fixed_t': 35235,
       'no_top_family': 19}}




def cut_graphs(left, right):
    graph = [0] * SIZE
    width = len(left)

    def visit(index, remaining):
        if index == width:
            if not any(remaining):
                yield tuple(graph)
            return
        after = width - index - 1
        must = tuple(j for j, value in enumerate(remaining) if value > after)
        optional = tuple(j for j, value in enumerate(remaining) if 0 < value <= after)
        needed = left[index] - len(must)
        if not 0 <= needed <= len(optional):
            return
        for last in combinations(optional, needed):
            selected = (*must, *last)
            graph[index] = mask(width + j for j in selected)
            for j in selected:
                graph[width + j] |= 1 << index
            yield from visit(index + 1, tuple(n - (j in selected) for j, n in enumerate(remaining)))
            for j in selected:
                graph[width + j] ^= 1 << index
        graph[index] = 0

    yield from visit(0, right)


def completions(cut, width, w_source):
    graph = list(cut)
    outside = tuple(i for i in range(width, SIZE) if i != w_source)
    eligible = tuple((i, j) for i, j in combinations(outside, 2) if not cut[i] & cut[j])

    def visit(first):
        yield tuple(graph)
        for index in range(first, len(eligible)):
            i, j = eligible[index]
            if graph[i] & graph[j]:
                continue
            graph[i] |= 1 << j
            graph[j] |= 1 << i
            yield from visit(index + 1)
            graph[i] ^= 1 << j
            graph[j] ^= 1 << i

    yield from visit(0)


def orientations(types):
    for mate_type in sorted(set(types)):
        rest = list(types)
        rest.remove(mate_type)
        yield (mate_type, *sorted(rest))


def specs(no_t):
    """A kind, ordered W types, mate roles, root source and selected marks."""
    if no_t:
        for types in ((D, R, R, R), (D, P, R, R), (E, R, R, R), (D, D, R, L), (D, D, R, R)):
            for ordered in orientations(types):
                yield "no_t", ordered, (0, 4, 5), 10, (11, 12, 13), -1
        return
    for mates in ((3, 4, 5), (4, 5, 6)):
        yield "t3", (D,) * 3, mates, 3, tuple(vertices(MARKS)), -1
    for mates in ((4, 5, 6), (5, 6, 7)):
        for types in ((T, T, T, T), (T, T, T, R), (T, T, R, R), (T, T, T, L)):
            yield "t4_omit_isolate", tuple(sorted(types)), mates, 4, (10, 11, 12), -1
    for mates in ((0, 4, 5), (0, 5, 6)):
        for types in ((T, T, T, T), (T, T, T, R), (T, T, T, P), (T, T, D, R), (T, T, T, D)):
            for ordered in orientations(types):
                yield "t4_covered", ordered, mates, 4, (11, 12, 13), 0
    for mates, selected_marks in (((4, 5, 6), (10, 12, 13)), ((5, 6, 7), (11, 12, 13))):
        for types in ((T, T, T, T), (T, T, T, R)):
            yield "t4_uncovered", tuple(sorted(types)), mates, 4, selected_marks, 5


def geometries(no_t, counts):
    cut_keys = set()
    graph_keys = set()
    for kind, types, mates, source, chosen_marks, omitted_mate in specs(no_t):
        width = len(types)
        d = tuple(int(i in mates) for i in range(SIZE))
        chosen_daughters = tuple(int(10 + mates.index(i) in chosen_marks) if d[i] else 0 for i in range(SIZE))
        w_source = source if source < SIZE else -1
        left = tuple(h - d[i] for i, (h, _) in enumerate(types))
        others = tuple(i for i in range(width, SIZE) if i != w_source)
        difference = sum(left) + sum(chosen_daughters[width:]) - (3 if w_source >= 0 else 0) - 2 * len(others)
        if difference < -1 or difference > 2:
            raise ValueError((kind, types, difference))
        sign = 1 if difference >= 0 else -1
        lows = tuple(c for _, c in types)
        colors = tuple((d[i], i == w_source, i == omitted_mate, lows[i] if i < width else 0) for i in range(SIZE))
        offsets = [{i: sign * exceptions.count(i) for i in others if i in exceptions}
                   for exceptions in combinations_with_replacement(others, abs(difference))]
        if kind == "t4_covered" and types == (T,) * 4:
            # A covered all-T row may spend its one raw unit on one excess,
            # balanced by the one unit of shortage that its cap allows.
            offsets.extend({a: -1, b: 1} for a in others for b in others if a != b)
        for perturbation in offsets:
            right = tuple((3 if i == w_source else 2 + perturbation.get(i, 0)) - chosen_daughters[i]
                          for i in range(width, SIZE))
            if min(right) < 0 or max(right) > width or sum(left) != sum(right):
                raise ValueError((kind, types, left, right))
            for cut in cut_graphs(left, right):
                counts[f"{kind}_labeled_cuts"] += 1
                key = kind, canonical(cut, labels=colors)
                if key in cut_keys:
                    continue
                cut_keys.add(key)
                counts[f"{kind}_cut_classes"] += 1
                for graph in completions(cut, width, w_source):
                    counts[f"{kind}_completions"] += 1
                    key = kind, canonical(graph, labels=colors)
                    if key in graph_keys:
                        continue
                    graph_keys.add(key)
                    counts[f"{kind}_geometry"] += 1
                    support = ((1 << width) - 1) | mask(chosen_marks)
                    adj = explicit_adjacency(graph, d, 0) + (0,)
                    if adj[source] & ~support or any(adj[i].bit_count() != h for i, (h, _) in enumerate(types)):
                        raise ValueError((kind, graph, d, source, support))
                    yield graph, d, source, support, lows, kind


def support_shapes(graph, adjacency):
    for selected in independent_masks(graph, W):
        width = selected.bit_count()
        if width < 3:
            continue
        inside = tuple(vertices(selected))
        outside = tuple(vertices(W ^ selected))
        barred = 0
        for i in inside:
            barred |= adjacency[i] & DAUGHTERS
        yield selected, width, inside, outside, barred


def parameters(adjacency, degrees, caps, supports):
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    maxima = []
    terminals = []
    for s, width, inside, outside, barred in supports:
        deficit = sum(7 - caps[i] for i in inside)
        grade = sum(grades[i] for i in inside)
        if deficit <= 2:
            for k in (3, 4):
                room = 3 * k - 10 + barred.bit_count()
                if deficit > room:
                    continue
                for marks in MARK_CHOICES[k]:
                    if marks & barred or grade - 5 * width < 30 - 4 * k + (marks & ISOLATES).bit_count():
                        continue
                    support = s | marks
                    shortage = sum(max(0, 2 - (adjacency[i] & support).bit_count()) for i in outside)
                    if deficit + shortage <= room:
                        maxima.append((support, room - deficit - shortage))
        for k, order, floor, cap in RANKS.get(width, ()):
            if width + deficit > cap or grade + 9 * k < floor:
                continue
            for marks in MARK_CHOICES[k]:
                if marks & barred:
                    continue
                total_grade = grade + 9 * k - (marks & ISOLATES).bit_count()
                if total_grade < floor:
                    continue
                support = s | marks
                crossings = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                excess = sum(max(0, q - 2) for q in crossings)
                shortage = sum(max(0, 2 - q) for q in crossings)
                terminals.append((support, order, total_grade, width + deficit + shortage, excess))
    return tuple(maxima), tuple(terminals)


def rows_at(adjacency, terminals, source, root_source, root, no_t, d_nodes, *, t=False):
    for support, order, grade, charge, excess in terminals:
        if support & (1 << source) or adjacency[source] & ~support:
            continue
        if source == root_source and (order != 12 or support != root):
            continue
        width = (support & W).bit_count()
        if t:
            if order != 12 or width not in (3, 4) or charge > 6:
                continue
            if width == 3 and support & W & ~d_nodes:
                continue
            allowance, slots, lows = grade - 65 - (excess - 1), 2, 5
        else:
            if width == 3 or (no_t and (order, width) != (12, 4)):
                continue
            if charge > (9 if order == 11 else 7):
                continue
            allowance = grade - (49 if order == 11 else 63) - excess
            slots, lows = (2, 6) if order == 11 else (3, 5)
        if allowance >= 0:
            yield support, order, lows, allowance, slots


def required_rank(source, high, low, order, support, root_source, root, no_t, d_nodes):
    width, total = (support & W).bit_count(), support.bit_count()
    if source == root_source and (order != 12 or support != root):
        return False
    if source in LEAVES:
        if no_t:
            return (order, total, width) == (12, 7, 4)
        return (order, total, width) == (11, 5, 4) or (order, total) == (12, 7) and width in (4, 5)
    if source < SIZE and (high, low) == (3, 7):
        return (order, total) == (12, 7) and (width == 4 or width == 3 and not (support & W & ~d_nodes))
    return True


class Projection(HighProjection):
    def __init__(self, adj, caps, maxima, root_source, root, no_t):
        self.maxima = frozenset(maxima)
        self.root_source = root_source
        self.root = root
        self.no_t = no_t
        self.d_nodes = mask(i for i, row in enumerate(adj[:SIZE]) if row.bit_count() == 4)
        super().__init__(adj, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if required_rank(source, self.degrees[source], low, row.n,
                                                          row.support, self.root_source, self.root, self.no_t, self.d_nodes))


def audit_options(adjacency, degrees, caps, root_source, root, no_t, maxima, terminals):
    candidates = (s for s in independent_masks(adjacency, FULL) if (s & MARKS).bit_count() >= 3)
    shape = Projection(adjacency, caps, candidates, root_source, root, no_t)
    lows = caps + MARK_LOWS
    sums = shape.sums(lows)
    expected = {(r.support, r.low_excess) for r in rows_for(shape, -1, lows, sums)}
    if set(maxima) != expected:
        raise ValueError(("maximum", set(maxima) - expected, expected - set(maxima)))
    for source in (*LEAVES, *(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7))):
        expected = {(r.support, r.order, r.low_excess, r.slots) for r in rows_for(shape, source, lows, sums)}
        actual = {(s, n, excess, slots) for s, n, _, excess, slots in
                  rows_at(adjacency, terminals, source, root_source, root, no_t, shape.d_nodes, t=source < SIZE)}
        if actual != expected:
            raise ValueError(("terminal", source, actual - expected, expected - actual))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def fixed_caps(degrees, fixed_lows, root_source, no_t):
    fixed = dict(enumerate(fixed_lows))
    if root_source < SIZE:
        fixed[root_source] = 7
    caps = tuple(fixed.get(i, min(6 if no_t and h == 3 else 7, 10 - h)) for i, h in enumerate(degrees))
    return fixed, caps


def top_geometry(case, *, audit=False):
    graph, daughters, root_source, root, fixed_lows, kind = case
    no_t = kind == "no_t"
    stats = Counter(geometry=1)
    adjacency = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    fixed, caps = fixed_caps(degrees, fixed_lows, root_source, no_t)
    d_nodes = mask(i for i, h in enumerate(degrees) if h == 4)
    supports = tuple(support_shapes(graph, adjacency))
    first = True
    while True:
        maxima, terminals = parameters(adjacency, degrees, caps, supports)
        if audit:
            audit_options(adjacency, degrees, caps, root_source, root, no_t, maxima, terminals)
        if first:
            first = False
            if not maxima:
                return stats
            stats["initial_maximum"] += 1
        t_rows = {i: tuple(rows_at(adjacency, terminals, i, root_source, root, no_t, d_nodes, t=True))
                  for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7)}
        if any(not t_rows[i] for i in t_rows if i in fixed):
            stats["missing_fixed_t"] += 1
            return stats
        drop = tuple(i for i, rows in t_rows.items() if not rows)
        if not drop:
            break
        caps = tuple(6 if i in drop else c for i, c in enumerate(caps))
    if not maxima:
        stats["lost_maximum"] += 1
        return stats
    leaves = {i: tuple(rows_at(adjacency, terminals, i, root_source, root, no_t, d_nodes)) for i in LEAVES}
    if not all(leaves.values()):
        stats["missing_leaf"] += 1
        return stats
    domains = {**leaves, **{i: rows for i, rows in t_rows.items() if i in fixed}}
    good = MARKS | mask(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                        if (h + c, c) in GOOD_TYPES)
    retained = []
    for maximum, allowance in maxima:
        filtered = {i: tuple(row for row in rows if not maximum & (1 << i)
                             or (maximum & row[0] & good).bit_count() <= row[4] + allowance)
                    for i, rows in domains.items()}
        if has_high_family(filtered, good):
            retained.append(maximum)
    if not retained:
        stats["no_top_family"] += 1
        return stats
    raise ValueError(f"Unexpected upper family for {case}: {retained}")


def replay(profile, workers):
    cuts = Counter()
    geometries_to_test = tuple(geometries(profile == "no-t", cuts))
    if cuts != EXPECTED_CUTS[profile]:
        raise ValueError(f"Unexpected {profile} rooted cut counts: {dict(cuts)}")
    print(f"{profile}: rooted cuts {dict(cuts)}", flush=True)
    sample = geometries_to_test[::max(1, len(geometries_to_test) // 24)]
    for case in sample:
        top_geometry(case, audit=True)
    print(f"{profile}: direct and inherited row sets agree on {len(sample)} samples", flush=True)
    counts = Counter()
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for index, stats in enumerate(pool.map(top_geometry, geometries_to_test, chunksize=6), 1):
            counts.update(stats)
            if index % 5000 == 0:
                print(f"{profile}: scanned {index} of {len(geometries_to_test)} rooted geometries", flush=True)
    if counts != EXPECTED_TOP[profile]:
        raise ValueError(f"Unexpected {profile} upper census: {dict(counts)}")
    print(f"{profile}: upper census {dict(counts)}, zero surviving geometries", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("no-t", "t"), help="Check one rank profile; defaults to both.")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else ("no-t", "t"):
        replay(profile, args.workers)
