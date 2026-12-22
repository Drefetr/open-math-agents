"""Centered XII cut replay for one isolate and three distinct daughter mates."""

import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path

import Order67FourteenHighMaxTenFourSpokesOneIsolateDistinct as base


class Projection(base.HighProjection):
    def __init__(self, adjacency, caps, root_source, root, no_t, d_nodes):
        self.root_source = root_source
        self.root = root
        self.no_t = no_t
        self.d_nodes = d_nodes
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source in (None, -1):
            return rows
        return tuple(
            row
            for row in rows
            if base.required_rank(
                source,
                self.degrees[source],
                low,
                row.n,
                row.support,
                self.root_source,
                self.root,
                self.no_t,
                self.d_nodes,
            )
        )


def audit_rows(adjacency, caps, root_source, root, no_t, d_nodes, rows):
    shape = Projection(adjacency, caps, root_source, root, no_t, d_nodes)
    lows = caps + base.MARK_LOWS
    sums = shape.sums(lows)
    try:
        for source, options in rows.items():
            actual = {(s, n, allowance, slots) for s, n, _, allowance, slots in options}
            expected = {
                (row.support, row.order, row.low_excess, row.slots)
                for row in base.rows_for(shape, source, lows, sums)
            }
            assert actual == expected, (source, actual - expected, expected - actual)
    finally:
        Projection.patterns.cache_clear()
        base.HighProjection.patterns.cache_clear()


def rejection(case, no_t, counts, audit):
    graph, daughters, source, root, fixed_lows, _ = case
    adjacency = base.explicit_adjacency(graph, daughters, 0) + (0,)
    degrees = tuple(row.bit_count() for row in adjacency[: base.SIZE])
    fixed, caps = base.fixed_caps(degrees, fixed_lows, source, no_t)
    d_nodes = base.mask(i for i, h in enumerate(degrees) if h == 4)
    supports = tuple(base.support_shapes(graph, adjacency))
    while True:
        _, cuts = base.parameters(adjacency, degrees, caps, supports)
        t_rows = {
            i: tuple(
                base.rows_at(adjacency, cuts, i, source, root, no_t, d_nodes, t=True)
            )
            for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
            if (h, c) == (3, 7)
        }
        if audit:
            audit_rows(adjacency, caps, source, root, no_t, d_nodes, t_rows)
            counts["audited T rows"] += len(t_rows)
        missing_t = {i for i, rows in t_rows.items() if not rows}
        if missing_t & fixed.keys():
            return "missing fixed T"
        if not missing_t:
            break
        caps = tuple(6 if i in missing_t else c for i, c in enumerate(caps))
    leaves = {
        i: tuple(base.rows_at(adjacency, cuts, i, source, root, no_t, d_nodes))
        for i in base.LEAVES
    }
    if audit:
        audit_rows(adjacency, caps, source, root, no_t, d_nodes, leaves)
        counts["audited leaf rows"] += len(leaves)
    if not all(leaves.values()):
        return "missing leaf"
    counts["all leaf ranks"] += 1
    local = leaves | {i: rows for i, rows in t_rows.items() if i in fixed}
    good = base.MARKS | base.mask(
        i
        for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h + c, c) in base.GOOD_TYPES
    )
    return None if base.has_high_family(local, good) else "no centered family"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("t", "no-t"), required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--audit-step", type=int, default=139)
    args = parser.parse_args()
    no_t = args.profile == "no-t"
    cuts = Counter()
    stages = {}
    survivors = 0
    with args.output.open("w", encoding="utf-8") as output:
        for index, case in enumerate(base.geometries(no_t, cuts)):
            counts = stages.setdefault(case[-1], Counter())
            counts["rooted geometries"] += 1
            audit = args.audit_step > 0 and index % args.audit_step == 0
            reason = rejection(case, no_t, counts, audit)
            if reason is None:
                survivors += 1
                print(
                    json.dumps({"survivor": index, "case": case}),
                    file=output,
                    flush=True,
                )
            else:
                counts[reason] += 1
            if (index + 1) % 2000 == 0:
                print(json.dumps({"scanned": index + 1, "stages": stages}), flush=True)
        assert cuts == base.EXPECTED_CUTS[args.profile]
        report = {"cut counts": cuts, "stages": stages, "survivors": survivors}
        print(json.dumps(report), file=output, flush=True)
        print(json.dumps(report), flush=True)
    return int(survivors != 0)


if __name__ == "__main__":
    raise SystemExit(main())
