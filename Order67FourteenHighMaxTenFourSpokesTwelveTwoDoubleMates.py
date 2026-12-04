"""Centered T-root cuts for four marks, two double mates and independence XII."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path

from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency, tight_domains
from Order67FourteenHighMaxTenFourSpokesOneIsolateDistinct import completions
from Order67FourteenHighMaxTenFourSpokesTwoDoubleMates import upper_options
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from order67_ten_eight_replay.projection import has_high_family

W = (1 << 10) - 1
MARKS = ((1 << 14) - 1) ^ W
LOWS = (8,) * 4
GOOD = ((9, 7), (10, 6), (10, 7))


def selected_types(width):
    if width == 4:
        for degrees in ((1, 3, 3, 3), (2, 2, 3, 3), (2, 3, 3, 3), (3, 3, 3, 3)):
            yield degrees, (7,) * 4, sum(degrees) - 10, 0
        return
    types = tuple((b - c, c) for b in (9, 10) for c in range(4, 8))
    for chosen in combinations_with_replacement(types, 3):
        grades = sum(h + c for h, c in chosen)
        delta = sum(7 - c for _, c in chosen)
        if grades >= 29 and delta <= 3:
            yield (
                tuple(h for h, _ in chosen),
                tuple(c for _, c in chosen),
                grades - 29,
                3 - delta,
            )


def cuts(width, attached, counts):
    source = width
    mate_a = width if attached else width + 1
    mate_b = mate_a + 1
    daughters = tuple(2 if i in (mate_a, mate_b) else 0 for i in range(10))
    chosen_daughters = tuple(
        (2 if i == mate_a else (7 - width) - 2 if i == mate_b else 0) for i in range(10)
    )
    support = ((1 << width) - 1) | (((1 << (7 - width)) - 1) << 10)
    rest = tuple(i for i in range(width + 1, 10) if i not in (mate_a, mate_b))
    special = tuple(i for i in range(width + 1, 10) if i in (mate_a, mate_b))
    seen = set()
    for left, fixed, excess, shortage in selected_types(width):
        colors = tuple(
            (d, i == source, chosen_daughters[i], fixed[i] if i < width else 0)
            for i, d in enumerate(daughters)
        )
        height = 2 + excess
        for tail in combinations_with_replacement(range(height + 1), len(rest)):
            for special_contacts in product(
                *(range(chosen_daughters[i], height + 1) for i in special)
            ):
                contact = {
                    source: 3,
                    **dict(zip(rest, tail, strict=True)),
                    **dict(zip(special, special_contacts, strict=True)),
                }
                right = tuple(
                    contact[i] - chosen_daughters[i] for i in range(width, 10)
                )
                others = (*tail, *special_contacts)
                if (
                    sum(left) != sum(right)
                    or sum(max(0, q - 2) for q in others) > excess
                    or sum(max(0, 2 - q) for q in others) > shortage
                ):
                    continue
                for graph in bipartite_cuts(left, right):
                    # Every T row chooses a daughter at each mate, so no T has a bare mate edge in W.
                    if any(
                        c + h == 10
                        and c == 7
                        and graph[i] & ((1 << mate_a) | (1 << mate_b))
                        for i, (h, c) in enumerate(zip(left, fixed, strict=True))
                    ):
                        continue
                    counts["labeled cuts after T mate test"] += 1
                    key = canonical(graph, labels=colors)
                    if key in seen:
                        continue
                    seen.add(key)
                    counts["cut orbits"] += 1
                    yield graph, daughters, source, support, fixed, colors


def rank(source, high, low, order, support, root_source, root):
    if source == root_source:
        return (order, support) == (12, root)
    width = (support & W).bit_count()
    if source >= 10:
        return (order, support.bit_count(), width) in (
            (11, 5, 4),
            (11, 5, 5),
            (12, 6, 4),
            (12, 7, 5),
        )
    if (high, low) == (3, 7):
        return order == 12 and support.bit_count() == 7 and width in (3, 4)
    return True


class Projection(HighProjection):
    def __init__(self, adjacency, caps, source, root):
        self.root_source = source
        self.root = root
        super().__init__(adjacency, 12, isolate_count=0, upper_lows=caps + LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source in (None, -1):
            return rows
        return tuple(
            r
            for r in rows
            if rank(
                source,
                self.degrees[source],
                low,
                r.n,
                r.support,
                self.root_source,
                self.root,
            )
        )


def test(graph, daughters, source, support, fixed, counts):
    adjacency = explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adjacency[:10])
    assert degrees[source] == 3
    fixed_caps = dict(enumerate(fixed)) | {source: 7}
    caps = tuple(fixed_caps.get(i, min(7, 10 - h)) for i, h in enumerate(degrees))
    order = tuple(i for i, attached in enumerate(daughters) if not attached) + tuple(
        i for i, attached in enumerate(daughters) if attached
    )
    relabeled = tuple(
        mask(j for j, v in enumerate(order) if graph[u] & (1 << v)) for u in order
    )
    center_rows = upper_options(
        relabeled, tuple(degrees[i] for i in order), tuple(caps[i] for i in order)
    )
    if not center_rows[10] or not center_rows[12]:
        return None
    counts["all upper leaf ranks"] += 1
    if any(
        not center_rows[order.index(i)]
        for i, c in fixed_caps.items()
        if (degrees[i], c) == (3, 7)
    ):
        return None
    counts["all upper fixed T ranks"] += 1
    shape = Projection(adjacency, caps, source, support)
    marks = tuple(range(10, 14))
    try:
        initial = tuple(
            (fixed_caps[i],)
            if i in fixed_caps
            else tuple(range(max(0, 6 - h), caps[i] + 1))
            for i, h in enumerate(degrees)
        )
        domains = tight_domains(shape, initial, LOWS, marks)
        if not domains:
            return None
        counts["refined domains"] += 1
        upper = tuple(map(max, domains)) + LOWS
        sums = shape.sums(upper)
        sources = (
            *marks,
            *(
                i
                for i, (h, c) in enumerate(zip(degrees, upper[:10], strict=True))
                if (h, c) == (3, 7) and i in fixed_caps
            ),
            -1,
        )
        rows = {
            i: tuple(
                (r.support, r.order, 0, r.low_excess, r.slots)
                for r in rows_for(shape, i, upper, sums)
            )
            for i in sources
        }
        if not has_high_family(
            {14 if i == -1 else i: r for i, r in rows.items()}, MARKS
        ):
            return {
                "graph": graph,
                "daughters": daughters,
                "source": source,
                "support": support,
                "fixed": fixed,
                "domains": domains,
                "upper marks-only family": False,
            }
        counts["upper joint on marks"] += 1
        residues = []
        for label in supported_labels(shape, degrees, domains, marks):
            counts["exact labels"] += 1
            lows = label + LOWS

            def row_filter(i, row):
                return i == -1 or rank(
                    i,
                    shape.degrees[i],
                    lows[i],
                    row.order,
                    row.support,
                    source,
                    support,
                )

            record = graph, daughters, 0, 0, label
            ok, _, stats = overlap_search(
                record, independence=12, row_filter=row_filter, low_good_types=GOOD
            )
            if ok:
                counts["exact joint"] += 1
                covered, required, coverage = overlap_search(
                    record,
                    independence=12,
                    row_filter=row_filter,
                    low_good_types=GOOD,
                    coverage=True,
                )
                counts["covered"] += covered
                residues.append(
                    {
                        "label": label,
                        "search": stats,
                        "covered": covered,
                        "requirements": required,
                        "coverage": coverage,
                    }
                )
        return {
            "graph": graph,
            "daughters": daughters,
            "source": source,
            "support": support,
            "fixed": fixed,
            "residues": residues,
        }
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(3, 4), required=True)
    parser.add_argument("--attached", action="store_true")
    parser.add_argument("--cut-only", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    seen = set()
    with args.output.open("w", encoding="utf-8") as output:
        for cut, daughters, source, support, fixed, colors in cuts(
            args.width, args.attached, counts
        ):
            for graph in completions(cut, args.width, source):
                degrees = tuple(
                    g.bit_count() + d for g, d in zip(graph, daughters, strict=True)
                )
                if max(degrees) > 10:
                    continue
                key = canonical(graph, labels=colors)
                if key in seen:
                    continue
                seen.add(key)
                counts["rooted geometries"] += 1
                if not args.cut_only:
                    result = test(graph, daughters, source, support, fixed, counts)
                    if result:
                        print(json.dumps(result), file=output, flush=True)
        print(json.dumps(counts), file=output, flush=True)
        print(json.dumps(counts), flush=True)
    return int(counts["covered"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
