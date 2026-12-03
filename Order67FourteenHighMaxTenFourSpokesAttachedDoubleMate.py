"""Rooted cut replay for four attached marks with daughter counts two, one, one."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFourSpokesOneIsolateDistinct import completions, cut_graphs
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family


EXPECTED = {'xi': ({'labeled_cuts': 20815, 'cut_classes': 246, 'completions': 40721, 'geometry': 19289},
        {'geometry': 19289,
         'grade_ten_possible': 19289,
         'initial_maximum': 17621,
         'missing_fixed_t': 17558,
         'no_top_family': 41,
         'joint_top': 7,
         'maximum_roots': 7,
         'lost_maximum': 15},
        {'geometry': 7, 'refined': 5, 'local': 5}),
 'xi5': ({'labeled_cuts': 6830, 'cut_classes': 38, 'completions': 832, 'geometry': 445},
         {'geometry': 445,
          'grade_ten_possible': 445,
          'initial_maximum': 405,
          'missing_fixed_t': 401,
          'lost_maximum': 2,
          'no_top_family': 1,
          'joint_top': 1,
          'maximum_roots': 2},
         {'geometry': 1, 'refined': 1, 'local': 1}),
 'xii6': ({'labeled_cuts': 444, 'cut_classes': 5, 'completions': 924, 'geometry': 284},
          {'geometry': 284,
           'grade_ten_possible': 284,
           'initial_maximum': 284,
           'missing_fixed_t': 284},
          {}),
 'xii7': ({'labeled_cuts': 103836, 'cut_classes': 2061, 'completions': 37010, 'geometry': 29238},
          {'geometry': 29238,
           'grade_ten_possible': 29235,
           'initial_maximum': 29235,
           'missing_fixed_t': 29062,
           'no_top_family': 94,
           'joint_top': 3,
           'maximum_roots': 5,
           'lost_grade_ten': 16,
           'missing_leaf': 60},
          {'geometry': 3, 'refined': 3, 'local': 3})}


SIZE = 10
SOURCE = 10
FULL = (1 << 14) - 1
W = (1 << SIZE) - 1
MARKS = FULL ^ W
LEAVES = tuple(vertices(MARKS))
MARK_LOWS = (8,) * 4
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(mask(group) for group in combinations(LEAVES, k)) for k in range(5)}
RANKS = {3: ((4, 12, 65, 6),), 4: ((1, 11, 49, 8), (2, 12, 58, 5), (3, 12, 63, 6)),
         5: ((0, 11, 49, 8), (2, 12, 63, 6))}


def specs(rank):
    """Each list fixes the W labels across the chosen side and its marked peers."""
    if rank == "xi":
        for other_mates, selected_peer, chosen_daughters in (((4, 5), 12, 2), ((1, 4), 13, 3)):
            daughters = (2,) + tuple(int(i in other_mates) for i in range(1, SIZE))
            una = tuple(i for i in range(4) if not daughters[i])
            for deficits in product(range(chosen_daughters), repeat=4):
                extra = sum(deficits)
                if extra > chosen_daughters - 1:
                    continue
                if any(deficits[a] > deficits[b] for a, b in zip(una, una[1:])):
                    continue
                yield 11, daughters, (selected_peer,), tuple((3 + d, 7 - d) for d in deficits)
    elif rank == "xi5":
        daughters = (2, 1, 1, 0, 0, 0, 0, 0, 0, 0)
        for grades in ((3, 3, 3, 3, 3), (2, 3, 3, 3, 3), (3, 2, 3, 3, 3), (3, 3, 3, 2, 3)):
            yield 11, daughters, (), tuple((h, 7) for h in grades)
    elif rank == "xii6":
        yield 12, (2, 0, 0, 0, 1, 1, 0, 0, 0, 0), (12, 13), ((3, 7),) * 4
    else:
        daughters = (2, 0, 0, 0, 0, 1, 1, 0, 0, 0)
        for first in (2, 3):
            for remaining in combinations_with_replacement(range(4), 4):
                if first + sum(remaining) >= 10:
                    yield 12, daughters, (12, 13), tuple((h, 7) for h in (first, *remaining))


def geometries(rank, counts):
    cut_keys = set()
    graph_keys = set()
    for order, daughters, chosen_marks, types in specs(rank):
        width = len(types)
        root_w = (1 << width) - 1
        outside = tuple(range(width, SIZE))
        mark_crossings = tuple(sum(SIZE + sum(daughters[:i]) + j in chosen_marks for j in range(daughters[i]))
                               for i in range(SIZE))
        left = tuple(h - daughters[i] for i, (h, _) in enumerate(types))
        difference = sum(left) + sum(mark_crossings[width:]) - 2 * len(outside)
        if rank == "xi" and not -2 <= difference <= 0 or rank == "xii6" and difference:
            raise ValueError((rank, types, daughters, difference))
        if rank == "xi5" and not 0 <= difference <= 1:
            raise ValueError((rank, types, daughters, difference))
        if rank == "xii7" and not 0 <= difference <= 5:
            raise ValueError((rank, types, daughters, difference))
        sign = 1 if difference >= 0 else -1
        lows = tuple(c for _, c in types)
        colors = tuple((daughters[i], mark_crossings[i], lows[i] if i < width else 0) for i in range(SIZE))
        for exceptional in combinations_with_replacement(outside, abs(difference)):
            right = tuple(2 + sign * exceptional.count(i) - mark_crossings[i] for i in outside)
            if min(right) < 0 or max(right) > width:
                continue
            for cut in cut_graphs(left, right):
                counts["labeled_cuts"] += 1
                key = canonical(cut, labels=colors)
                if key in cut_keys:
                    continue
                cut_keys.add(key)
                counts["cut_classes"] += 1
                for graph in completions(cut, width, -1):
                    counts["completions"] += 1
                    key = canonical(graph, labels=colors)
                    if key in graph_keys:
                        continue
                    graph_keys.add(key)
                    counts["geometry"] += 1
                    support = root_w | mask(chosen_marks)
                    adjacency = explicit_adjacency(graph, daughters, 0)
                    if adjacency[SOURCE] & ~support or any(adjacency[i].bit_count() != h
                                                          for i, (h, _) in enumerate(types)):
                        raise ValueError((rank, graph, daughters, support, types))
                    yield graph, daughters, order, support, lows


def support_shapes(graph, adjacency):
    for selected in independent_masks(graph, W):
        width = selected.bit_count()
        if width < 3:
            continue
        inside = tuple(vertices(selected))
        outside = tuple(vertices(W ^ selected))
        barred = 0
        for i in inside:
            barred |= adjacency[i] & MARKS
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
                    if marks & barred or grade - 5 * width < 30 - 4 * k:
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
                total_grade = grade + 9 * k
                if total_grade < floor:
                    continue
                support = s | marks
                crossings = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
                excess = sum(max(0, q - 2) for q in crossings)
                shortage = sum(max(0, 2 - q) for q in crossings)
                terminals.append((support, order, total_grade, width + deficit + shortage, excess))
    return tuple(maxima), tuple(terminals)


def rows_at(adjacency, terminals, source, root_order, root, *, t=False):
    for support, order, grade, charge, excess in terminals:
        if support & (1 << source) or adjacency[source] & ~support:
            continue
        if source == SOURCE and (order != root_order or support != root):
            continue
        width, total = (support & W).bit_count(), support.bit_count()
        if t:
            if (order, total) != (12, 7) or width not in (3, 4) or charge > 6:
                continue
            allowance, slots, lows = grade - 65 - (excess - 1), 2, 5
        else:
            if width == 3:
                continue
            floor, cap, slots, lows = (49, 8, 2, 6) if order == 11 else (
                (58, 5, 4, 5) if total == 6 else (63, 6, 3, 5))
            if charge > cap + 1:
                continue
            allowance = grade - floor - excess
        if allowance >= 0:
            yield support, order, lows, allowance, slots


def required_rank(source, high, low, order, support, root_order, root):
    width, total = (support & W).bit_count(), support.bit_count()
    if source == SOURCE and (order != root_order or support != root):
        return False
    if source in LEAVES:
        return (order, total, width) in ((11, 5, 4), (11, 5, 5), (12, 6, 4), (12, 7, 4), (12, 7, 5))
    if source < SIZE and (high, low) == (3, 7):
        return (order, total) == (12, 7) and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adj, caps, maxima, root_order, root):
        self.maxima = frozenset(maxima)
        self.root_order = root_order
        self.root = root
        super().__init__(adj, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source == -1:
            return tuple(row for row in rows if row.support in self.maxima)
        if source is None:
            return rows
        return tuple(row for row in rows if required_rank(source, self.degrees[source], low, row.n,
                                                          row.support, self.root_order, self.root))


def audit_options(adjacency, degrees, caps, root_order, root, maxima, terminals):
    candidates = (s for s in independent_masks(adjacency, FULL) if (s & MARKS).bit_count() >= 3)
    shape = Projection(adjacency, caps, candidates, root_order, root)
    lows = caps + MARK_LOWS
    sums = shape.sums(lows)
    expected = {(r.support, r.low_excess) for r in rows_for(shape, -1, lows, sums)}
    if set(maxima) != expected:
        raise ValueError(("maximum", set(maxima) - expected, expected - set(maxima)))
    for source in (*LEAVES, *(i for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7))):
        expected = {(r.support, r.order, r.low_excess, r.slots) for r in rows_for(shape, source, lows, sums)}
        actual = {(s, n, excess, slots) for s, n, _, excess, slots in
                  rows_at(adjacency, terminals, source, root_order, root, t=source < SIZE)}
        if actual != expected:
            raise ValueError(("terminal", source, actual - expected, expected - actual))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def fixed_caps(degrees, fixed_lows):
    fixed = dict(enumerate(fixed_lows))
    caps = tuple(fixed.get(i, min(7, 10 - h)) for i, h in enumerate(degrees))
    return fixed, caps


def top_geometry(case, *, audit=False):
    graph, daughters, root_order, root, fixed_lows = case
    stats = Counter(geometry=1)
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    fixed, caps = fixed_caps(degrees, fixed_lows)
    supports = tuple(support_shapes(graph, adjacency))
    first = True
    while True:
        maxima, terminals = parameters(adjacency, degrees, caps, supports)
        if first:
            if audit:
                audit_options(adjacency, degrees, caps, root_order, root, maxima, terminals)
            first = False
            if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
                return stats, None
            stats["grade_ten_possible"] += 1
            if not maxima:
                return stats, None
            stats["initial_maximum"] += 1
        t_rows = {i: tuple(rows_at(adjacency, terminals, i, root_order, root, t=True))
                  for i, (h, c) in enumerate(zip(degrees, caps, strict=True)) if (h, c) == (3, 7)}
        if any(not t_rows[i] for i in t_rows if i in fixed):
            stats["missing_fixed_t"] += 1
            return stats, None
        drop = tuple(i for i, rows in t_rows.items() if not rows)
        if not drop:
            break
        caps = tuple(6 if i in drop else c for i, c in enumerate(caps))
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        stats["lost_grade_ten"] += 1
        return stats, None
    if not maxima:
        stats["lost_maximum"] += 1
        return stats, None
    leaves = {i: tuple(rows_at(adjacency, terminals, i, root_order, root)) for i in LEAVES}
    if not all(leaves.values()):
        stats["missing_leaf"] += 1
        return stats, None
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
        return stats, None
    stats["joint_top"] += 1
    stats["maximum_roots"] += len(retained)
    return stats, (graph, daughters, root_order, root, fixed_lows, tuple(retained))


def exact_geometry(case):
    graph, daughters, root_order, root, fixed_lows, maxima = case
    stats = Counter(geometry=1)
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    fixed, caps = fixed_caps(degrees, fixed_lows)
    shape = Projection(adjacency, caps, maxima, root_order, root)
    marks = tuple(vertices(MARKS))
    ranges = tuple((c,) if i in fixed else tuple(range(max(0, 6 - h), c + 1))
                   for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
    domains = tight_domains(shape, ranges, MARK_LOWS, marks)
    labels = ()
    if domains and any(h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)):
        stats["refined"] += 1
        labels = tuple(c for c in supported_labels(shape, degrees, domains, marks)
                       if any(h + low == 10 for h, low in zip(degrees, c, strict=True)))
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()
    stats["local"] += len(labels)
    joint = []
    for label in labels:
        record = graph, daughters, 0, 0, label
        lows = label + MARK_LOWS

        def row_filter(source, row):
            if source == -1:
                return row.support in maxima
            return required_rank(source, adjacency[source].bit_count(), lows[source], row.order, row.support, root_order, root)

        if overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
            stats["joint"] += 1
            covered, need, _ = overlap_search(record, coverage=True, row_filter=row_filter, low_good_types=GOOD_TYPES)
            stats["coverage"] += covered
            joint.append((record, root, maxima, covered, need))
    return stats, joint


def replay(rank, workers):
    cuts, top, exact = Counter(), Counter(), Counter()
    cases = tuple(geometries(rank, cuts))
    print(f"{rank} cut census", dict(cuts), flush=True)
    sample = cases[::max(1, len(cases) // 24)]
    for case in sample:
        top_geometry(case, audit=True)
    print(f"{rank} rank row sets agreed on {len(sample)} geometries", flush=True)

    seeds = []
    joint = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for stats, record in pool.map(top_geometry, cases, chunksize=6):
            top.update(stats)
            if record:
                seeds.append(record)
        print(f"{rank} upper census", dict(top), flush=True)
        for stats, records in pool.map(exact_geometry, seeds, chunksize=2):
            exact.update(stats)
            joint.extend(records)

    print(f"{rank} exact census", dict(exact), flush=True)
    if (dict(cuts), dict(top), dict(exact)) != EXPECTED[rank] or joint:
        raise ValueError(f"Unexpected {rank} replay result: {cuts}, {top}, {exact}, {joint}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", choices=tuple(EXPECTED), help="check only one rooted terminal rank")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    for rank in (args.rank,) if args.rank else EXPECTED:
        replay(rank, args.workers)
