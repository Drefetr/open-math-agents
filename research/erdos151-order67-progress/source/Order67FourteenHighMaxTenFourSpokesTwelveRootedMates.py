"""Replay the four-mark triple-mate and isolated double-mate centered cuts at XII."""

import argparse
import json
from collections import Counter
from functools import cache, partial
from pathlib import Path

import Order67FourteenHighMaxTenFourSpokesAttachedTripleMate as triple
import Order67FourteenHighMaxTenFourSpokesOneIsolateDoubleMate as double
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67TerminalScreen import independent_masks, vertices


class Projection(triple.HighProjection):
    def __init__(self, adjacency, caps, rank):
        self.rank = rank
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + triple.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source in (None, -1):
            return rows
        return tuple(
            row
            for row in rows
            if self.rank(source, self.degrees[source], low, row.n, row.support)
        )


def cases(profile, counts):
    if profile in ("four", "five"):
        for graph, daughters, fixed, root in triple.geometries(profile, counts):
            yield graph, daughters, fixed, root, 0, partial(triple.rank, root=root)
    else:
        for graph, daughters, fixed, order, root in double.rooted_geometry(
            int(profile), counts
        ):
            yield (
                graph,
                daughters,
                fixed,
                root,
                1,
                partial(double.keep_rank, root_order=order, root=root),
            )


def direct_maxima(adjacency, lows, degrees):
    full = (1 << len(adjacency)) - 1
    grade = tuple(c + h for c, h in zip(lows, degrees, strict=True))
    result = {}
    for support in independent_masks(adjacency, full):
        width = support.bit_count()
        if width > 12:
            continue
        excess = sum(
            max(0, (adjacency[i] & support).bit_count() - 2)
            for i in vertices(full ^ support)
        )
        allowance = (
            5 * (12 - width) + sum(grade[i] for i in vertices(support)) - excess - 84
        )
        if allowance >= 0:
            result[support] = allowance
    return result


def check(case, counts, sample):
    graph, daughters, fixed, root, isolates, rank = case
    adjacency = triple.explicit_adjacency(graph, daughters, 0) + (0,) * isolates
    degrees = tuple(row.bit_count() for row in adjacency[:10])
    if max(degrees) > 10:
        return None
    caps = fixed + tuple(min(7, 10 - h) for h in degrees[len(fixed) :])
    if root.bit_count() == 5 and root & ~triple.W:
        assert all(
            c + h == 10 for c, h in zip(fixed, degrees[: len(fixed)], strict=True)
        )
    forced = tuple(
        i
        for i, (h, c) in enumerate(zip(degrees[: len(fixed)], fixed, strict=True))
        if (h, c) == (3, 7)
    )
    gate = double.optimistic_t_sources(
        adjacency, degrees, caps, forced, isolate_mask=isolates << 13
    )
    counts["fixed T support"] += gate
    if not sample and not gate:
        return None
    marks = tuple(range(10, 14))
    shape = Projection(adjacency, caps, rank)
    lows = caps + triple.MARK_LOWS
    sums = shape.sums(lows)
    try:
        if sample:
            exact_gate = all(shape.possible(shape.patterns(i, 7), sums) for i in forced)
            assert gate == exact_gate, (graph, daughters, fixed)
            maxima = rows_for(shape, -1, lows, sums)
            direct = direct_maxima(adjacency, lows, shape.degrees)
            assert direct == {row.support: row.low_excess for row in maxima}
            counts["audited geometries"] += 1
            counts["audited maximum rows"] += len(direct)
        if (
            not gate
            or not shape.possible(shape.global_options, sums)
            or not all(shape.possible(shape.patterns(i, 8), sums) for i in marks)
        ):
            return None
        counts["upper max and mark ranks"] += 1
        ranges = tuple(
            (c,) if i < len(fixed) else tuple(range(max(0, 6 - h), c + 1))
            for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
        )
        domains = triple.tight_domains(shape, ranges, triple.MARK_LOWS, marks)
        if not domains or not any(
            h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)
        ):
            return {
                "graph": graph,
                "daughters": daughters,
                "root": root,
                "fixed": fixed,
                "refined": False,
            }
        counts["refined"] += 1
        exact = []
        for label in triple.supported_labels(shape, degrees, domains, marks):
            if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                continue
            counts["exact labels"] += 1
            typed = label + triple.MARK_LOWS

            def row_filter(source, row):
                return source == -1 or rank(
                    source, shape.degrees[source], typed[source], row.order, row.support
                )

            record = graph, daughters, 0, isolates, label
            joint, _, stats = overlap_search(
                record,
                independence=12,
                row_filter=row_filter,
                low_good_types=triple.GOOD_TYPES,
            )
            counts["exact joint"] += joint
            item = {"label": label, "joint": joint, "search": stats}
            if joint:
                covered, required, cov_stats = overlap_search(
                    record,
                    independence=12,
                    row_filter=row_filter,
                    coverage=True,
                    low_good_types=triple.GOOD_TYPES,
                )
                item.update(
                    covered=covered, required=required, coverage_search=cov_stats
                )
                counts["covered residues"] += covered
            exact.append(item)
        return {
            "graph": graph,
            "daughters": daughters,
            "root": root,
            "fixed": fixed,
            "refined": True,
            "exact": exact,
        }
    finally:
        Projection.patterns.cache_clear()
        triple.HighProjection.patterns.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--profile", choices=("four", "five", "11", "12"), required=True
    )
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    with args.output.open("w", encoding="utf-8") as output:
        for index, case in enumerate(cases(args.profile, counts)):
            record = check(case, counts, index % 17 == 0)
            if record:
                print(json.dumps({"index": index, **record}), file=output, flush=True)
            if (index + 1) % 500 == 0:
                print(
                    json.dumps({"processed": index + 1, "counts": counts}), flush=True
                )
        print(
            json.dumps({"profile": args.profile, "counts": counts}),
            file=output,
            flush=True,
        )
    print(json.dumps({"profile": args.profile, "counts": counts}), flush=True)
    return int(counts["covered residues"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
