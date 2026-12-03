"""Rooted XI and XII at a daughter of the double mate, with one isolated mark."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import independent_masks, vertices


SIZE = 10
ISOLATE = 13
FIXED_SOURCES = (10, 11, 12, ISOLATE)
ROOT_SOURCE = 10
OTHER_FAMILY = 12
W = (1 << SIZE) - 1
FULL = (1 << 14) - 1
MARKS = FULL ^ W
MARK_LOWS = (8,) * len(FIXED_SOURCES)
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
MARK_CHOICES = {k: tuple(sum(1 << i for i in marks) for marks in combinations(FIXED_SOURCES, k))
                for k in (3, 4)}
EXPECTED = {
    11: {"labeled_cuts": 2164, "cut_classes": 19, "completions": 2228, "rooted_graphs": 856,
         "top_fixed_t": 6, "maximum": 6, "top_local": 6},
    12: {"labeled_cuts": 18912, "cut_classes": 657, "completions": 9392, "rooted_graphs": 6794,
         "top_fixed_t": 83, "maximum": 83, "top_local": 82, "refined": 6, "local_labels": 6},
}
EXPECTED_AUDIT = {11: 9, 12: 71}


def margins(order):
    if order == 11:
        yield (1, 3, 3, 3), (0, 2, 2, 2, 2, 2), (7, 7, 7, 7)
        yield (1, 3, 3, 3), (1, 1, 2, 2, 2, 2), (7, 7, 7, 7)
        yield (2, 3, 3, 3), (1, 2, 2, 2, 2, 2), (6, 7, 7, 7)
        yield (1, 4, 3, 3), (1, 2, 2, 2, 2, 2), (7, 6, 7, 7)
        return
    for rows in product(range(2), *(range(4),) * 4):
        if tuple(sorted(rows[1:])) != rows[1:] or sum(rows) < 9:
            continue
        for columns in product(range(1, 6), *(range(2, 6),) * 4):
            if tuple(sorted(columns[1:])) == columns[1:] and sum(rows) == sum(columns):
                yield rows, columns, (7,) * 5


def rooted_geometry(order, counts):
    seen_cuts = set()
    seen_graphs = set()
    for rows, columns, fixed in margins(order):
        width = len(rows)
        daughters = tuple(2 if i == 0 else int(i == width) for i in range(SIZE))
        colors = tuple((d, fixed[i] if i < width else 0) for i, d in enumerate(daughters))
        for cut in bipartite_cuts(rows, columns):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in seen_cuts:
                continue
            seen_cuts.add(key)
            counts["cut_classes"] += 1
            for graph in finish_cuts(cut, selected=width):
                counts["completions"] += 1
                key = canonical(graph, labels=colors)
                if key not in seen_graphs:
                    seen_graphs.add(key)
                    counts["rooted_graphs"] += 1
                    root = ((1 << width) - 1) | (1 << OTHER_FAMILY) | ((order == 12) << ISOLATE)
                    yield graph, daughters, fixed, order, root


def keep_rank(source, high, low, order, support, root_order, root):
    if source == -1:
        return (support & MARKS).bit_count() >= 3
    if source == ROOT_SOURCE:
        return (order, support) == (root_order, root)
    width = (support & W).bit_count()
    total = support.bit_count()
    if source == 11:
        return (order, total, width) in ((11, 5, 4), (12, 7, 5))
    if source == 12:
        return (order, total, width) in ((11, 5, 4), (12, 7, 4), (12, 7, 5))
    if (high, low) == (3, 7):
        return (order, total) == (12, 7) and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adjacency, caps, root_order, root):
        self.root_order = root_order
        self.root = root
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None:
            return rows
        return tuple(row for row in rows if keep_rank(source, self.degrees[source], low,
                                                        row.n, row.support, self.root_order, self.root))


def optimistic_t_sources(adjacency, degrees, caps, forced, *, isolate_mask=1 << ISOLATE):
    remaining = set(forced)
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for chosen in independent_masks(adjacency, W):
        width = chosen.bit_count()
        if width not in (3, 4):
            continue
        selected = tuple(vertices(chosen))
        deficit = sum(8 - caps[i] for i in selected)
        if deficit > 6:
            continue
        grade = sum(grades[i] for i in selected) + 9 * (7 - width)
        if grade < 65:
            continue
        barred = 0
        for i in selected:
            barred |= adjacency[i] & MARKS
        for marks in MARK_CHOICES[7 - width]:
            if marks & barred:
                continue
            support = chosen | marks
            sources = tuple(i for i in remaining if not (support & (1 << i)) and not (adjacency[i] & ~support))
            if not sources:
                continue
            crossings = tuple((adjacency[i] & support).bit_count() for i in vertices(FULL ^ support))
            shortage = sum(max(0, 2 - q) for q in crossings)
            excess = sum(max(0, q - 2) for q in crossings) - 1
            if deficit + shortage <= 6 and grade - (marks & isolate_mask).bit_count() >= 65 + excess:
                remaining.difference_update(sources)
                if not remaining:
                    return True
    return not remaining


def exact(case, counts, audit=False):
    graph, daughters, fixed, root_order, root = case
    adjacency = explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    caps = fixed + tuple(min(7, 10 - h) for h in degrees[len(fixed):])
    forced = tuple(i for i, (h, c) in enumerate(zip(degrees[:len(fixed)], fixed, strict=True))
                   if (h, c) == (3, 7))
    if not forced:
        raise ValueError("The rooted row requires a grade-ten nonmark")
    top_ok = optimistic_t_sources(adjacency, degrees, caps, forced)
    if audit:
        shape = Projection(adjacency, caps, root_order, root)
        sums = shape.sums(caps + MARK_LOWS)
        reference = all(shape.possible(shape.patterns(i, 7), sums) for i in forced)
        if top_ok != reference:
            raise ValueError(f"Direct and inherited source gates disagree at {graph}")
        counts["audited"] += 1
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()
    if not top_ok:
        return
    counts["top_fixed_t"] += 1
    shape = Projection(adjacency, caps, root_order, root)
    top_lows = caps + MARK_LOWS
    top_sums = shape.sums(top_lows)
    maximum = shape.possible(shape.global_options, top_sums)
    counts["maximum"] += maximum
    if maximum and all(
        shape.possible(shape.patterns(i, top_lows[i]), top_sums)
        for i in (*FIXED_SOURCES, *forced)
    ):
        counts["top_local"] += 1
        ranges = tuple((c,) if i < len(fixed) else tuple(range(max(0, 6 - h), c + 1))
                       for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
        domains = tight_domains(shape, ranges, MARK_LOWS, FIXED_SOURCES)
        if domains:
            counts["refined"] += 1
            for label in supported_labels(shape, degrees, domains, FIXED_SOURCES):
                counts["local_labels"] += 1
                lows = label + MARK_LOWS
                record = graph, daughters, 0, 1, label

                def row_filter(source, row):
                    return keep_rank(source, shape.degrees[source], lows[source], row.order, row.support,
                                     root_order, root)

                if overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
                    raise ValueError(f"Unexpected joint terminal family at {record}")
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(order, audit):
    counts = Counter()
    for index, case in enumerate(rooted_geometry(order, counts)):
        exact(case, counts, audit=audit and index % 97 == 0)
    audited = counts.pop("audited", 0)
    if counts != EXPECTED[order] or audited != (EXPECTED_AUDIT[order] if audit else 0):
        raise ValueError(f"Unexpected order {order} census {counts}, audit count {audited}")
    print(f"Order {order} rooted census", dict(counts), "zero joint", flush=True)
    if audit:
        print(f"Direct and inherited source gates agree on {audited} samples", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="also compare upper gates with the generic projection")
    args = parser.parse_args()
    replay(11, args.audit)
    replay(12, args.audit)
