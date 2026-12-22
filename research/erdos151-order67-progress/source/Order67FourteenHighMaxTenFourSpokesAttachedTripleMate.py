"""Rooted XI at a daughter of a triple mate with one singleton mate."""

import argparse
from collections import Counter
from functools import cache
from itertools import product

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenFourSpokesOneIsolateDoubleMate import optimistic_t_sources
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighSixXSevenUsedGradeTen import canonical


SIZE = 10
W = (1 << SIZE) - 1
FULL = (1 << 14) - 1
MARKS = FULL ^ W
LEAVES = (10, 11, 12, 13)
MARK_LOWS = (8,) * 4
GOOD_TYPES = ((9, 7), (10, 6), (10, 7))
D4 = (3, 0, 0, 0, 1, 0, 0, 0, 0, 0)
D5 = (3, 1, 0, 0, 0, 0, 0, 0, 0, 0)
EXPECTED = {
    "four": {"labeled_cuts": 2569, "cut_classes": 35, "completions": 3450, "rooted_graphs": 1285,
             "top": 16, "refined": 3, "local": 3},
    "five": {"labeled_cuts": 724, "cut_classes": 9, "completions": 122, "rooted_graphs": 47, "top": 3},
}
EXPECTED_AUDIT = {"four": 14, "five": 1}


def margins(mode):
    if mode == "four":
        for extra in ((0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (2, 0, 0, 0),
                      (0, 2, 0, 0), (1, 1, 0, 0), (0, 1, 1, 0)):
            fixed = tuple(7 - x for x in extra)
            chosen = tuple(3 + x - d for x, d in zip(extra, D4[:4], strict=True))
            for shortages in product(range(2), *(range(3),) * 5):
                if sum(shortages) != 2 - sum(extra) or tuple(sorted(shortages[1:])) != shortages[1:]:
                    continue
                omitted = tuple(2 - x - d for x, d in zip(shortages, D4[4:], strict=True))
                yield chosen, omitted, D4, fixed, 1 << 13
    else:
        yield (0, 1, 3, 3, 3), (2,) * 5, D5, (7,) * 5, 0
        yield (0, 2, 2, 3, 3), (2,) * 5, D5, (7,) * 5, 0
        yield (0, 2, 3, 3, 3), (3, 2, 2, 2, 2), D5, (7,) * 5, 0


def geometries(mode, counts):
    cut_keys, graph_keys = set(), set()
    for chosen, omitted, daughters, fixed, marks in margins(mode):
        width = len(chosen)
        colors = tuple((d, fixed[i] if i < width else 0) for i, d in enumerate(daughters))
        if sum(chosen) != sum(omitted):
            raise ValueError((chosen, omitted))
        for cut in bipartite_cuts(chosen, omitted):
            counts["labeled_cuts"] += 1
            key = canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts["cut_classes"] += 1
            for graph in finish_cuts(cut, selected=width):
                counts["completions"] += 1
                key = canonical(graph, labels=colors)
                if key not in graph_keys:
                    graph_keys.add(key)
                    counts["rooted_graphs"] += 1
                    yield graph, daughters, fixed, ((1 << width) - 1) | marks


def rank(source, high, low, order, support, root):
    if source == -1:
        return (support & MARKS).bit_count() >= 3
    if source == 10:
        return (order, support) == (11, root)
    width = (support & W).bit_count()
    total = support.bit_count()
    if source in (11, 12):
        return (order, total) == (11, 5) and width in (4, 5)
    if source == 13:
        return ((order, total) == (11, 5) and width in (4, 5)) or (order, total, width) == (12, 7, 4)
    if (high, low) == (3, 7):
        return (order, total) == (12, 7) and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adjacency, caps, root):
        self.root = root
        super().__init__(adjacency, 13, isolate_count=0, upper_lows=caps + MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None:
            return rows
        return tuple(row for row in rows if rank(source, self.degrees[source], low, row.n, row.support, self.root))


def test(case, counts, audit=False):
    graph, daughters, fixed, root = case
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:SIZE])
    if max(degrees) > 10:
        return
    caps = fixed + tuple(min(7, 10 - h) for h in degrees[len(fixed):])
    forced = tuple(i for i, (h, c) in enumerate(zip(degrees[:len(fixed)], fixed, strict=True)) if (h, c) == (3, 7))
    gate = optimistic_t_sources(adjacency, degrees, caps, forced, isolate_mask=0)
    if not gate and not audit:
        return
    shape = Projection(adjacency, caps, root)
    sums = shape.sums(caps + MARK_LOWS)
    if audit:
        reference = all(shape.possible(shape.patterns(i, 7), sums) for i in forced)
        if gate != reference:
            raise ValueError(f"Upper rank disagreement at {graph}")
        counts["audited"] += 1
    if gate and shape.possible(shape.global_options, sums) and all(
        shape.possible(shape.patterns(i, 8), sums) for i in LEAVES
    ):
        counts["top"] += 1
        ranges = tuple((c,) if i < len(fixed) else tuple(range(max(0, 6 - h), c + 1))
                       for i, (h, c) in enumerate(zip(degrees, caps, strict=True)))
        domains = tight_domains(shape, ranges, MARK_LOWS, LEAVES)
        if domains:
            counts["refined"] += 1
            for label in supported_labels(shape, degrees, domains, LEAVES):
                counts["local"] += 1
                lows = label + MARK_LOWS
                record = graph, daughters, 0, 0, label

                def row_filter(i, row):
                    return rank(i, shape.degrees[i], lows[i], row.order, row.support, root)

                if overlap_search(record, row_filter=row_filter, low_good_types=GOOD_TYPES)[0]:
                    raise ValueError(f"Unexpected joint terminal family at {record}")
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def replay(mode, audit):
    counts = Counter()
    for case in geometries(mode, counts):
        test(case, counts, audit=audit and counts["rooted_graphs"] % 97 == 1)
    audited = counts.pop("audited", 0)
    if counts != EXPECTED[mode] or audited != (EXPECTED_AUDIT[mode] if audit else 0):
        raise ValueError(f"Unexpected {mode}-nonmark census {counts}, audit count {audited}")
    print(f"Rooted XI with {mode} nonmarks", dict(counts), "zero joint", flush=True)
    if audit:
        print(f"Direct and inherited source gates agree on {audited} samples", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="also compare upper gates with the generic projection")
    args = parser.parse_args()
    replay("four", args.audit)
    replay("five", args.audit)
