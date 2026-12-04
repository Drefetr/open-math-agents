"""Replay the remaining pair-free one-isolate profiles at independence twelve."""

import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path

import Order67FourteenHighMaxTenFiveSpokesOneIsolateMates as base


class Projection(base.HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source in (None, -1):
            return options
        return tuple(
            row
            for row in options
            if base.required_rank(source, self.degrees[source], low, row.n, row.support)
        )


def replay_graph(graph, profile, index):
    counts = Counter()
    survivors = []
    supports = base.geometry_supports(graph)
    sources = (*base.LEAVES, 13)
    for daughters in base.placements(graph, profile):
        counts["attachment orbits"] += 1
        adjacency = base.explicit_adjacency(graph, daughters, 0) + (0,)
        degrees = tuple(row.bit_count() for row in adjacency[: base.SIZE])
        if max(degrees) < 3:
            continue
        caps = tuple(min(7, 10 - h) for h in degrees)
        while True:
            parameters = base.support_labels(adjacency, caps, degrees, supports)
            cuts = tuple(base.leaf_cuts(adjacency, parameters))
            leaves = {
                i: tuple(base.terminal_rows(adjacency, cuts, i)) for i in base.LEAVES
            }
            if not all(leaves.values()):
                break
            remove = {
                i
                for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                if (h, c) == (3, 7)
                and not any(base.terminal_rows(adjacency, cuts, i, t_source=True))
            }
            if not remove:
                break
            caps = tuple(6 if i in remove else c for i, c in enumerate(caps))
        if not all(leaves.values()) or not any(
            h + c == 10 for h, c in zip(degrees, caps, strict=True)
        ):
            continue
        counts["clipped leaf ranks"] += 1
        if not base.has_high_family(leaves, base.MARKS):
            continue
        counts["upper leaf family"] += 1
        shape = Projection(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )
        try:
            ranges = tuple(
                tuple(range(max(0, 6 - h), c + 1))
                for h, c in zip(degrees, caps, strict=True)
            )
            domains = base.tight_domains(shape, ranges, base.MARK_LOWS, sources)
            if not domains or not any(
                h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)
            ):
                continue
            counts["refined geometry"] += 1
            for label in base.supported_labels(shape, degrees, domains, sources):
                if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                    continue
                counts["exact labels"] += 1
                lows = label + base.MARK_LOWS

                def rank_filter(source, row):
                    return base.required_rank(
                        source,
                        adjacency[source].bit_count(),
                        lows[source],
                        row.order,
                        row.support,
                    )

                record = graph, daughters, 0, 1, label
                accepted, _, detail = base.overlap_search(
                    record,
                    independence=12,
                    row_filter=rank_filter,
                    low_good_types=base.GOOD_TYPES,
                )
                if not accepted:
                    continue
                counts["joint labels"] += 1
                covered, _, coverage = base.overlap_search(
                    record,
                    independence=12,
                    coverage=True,
                    row_filter=rank_filter,
                    low_good_types=base.GOOD_TYPES,
                )
                counts["covered labels"] += covered
                survivors.append(
                    {
                        "daughters": daughters,
                        "lows": label,
                        "search": detail,
                        "covered": covered,
                        "coverage": coverage,
                    }
                )
        finally:
            Projection.patterns.cache_clear()
            base.HighProjection.patterns.cache_clear()
    return {
        "atlas index": index,
        "graph": graph,
        "profile": profile,
        "counts": dict(counts),
        "survivors": survivors,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("211", "1111"), required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    atlas = base.triangle_free_atlas(base.SIZE)
    assert len(atlas) == 1897
    totals = Counter()
    with args.output.open("w", encoding="utf-8") as output:
        for index, graph in enumerate(atlas):
            row = replay_graph(graph, args.profile, index)
            totals.update(row["counts"])
            print(json.dumps(row), file=output, flush=True)
            if row["survivors"]:
                print(json.dumps(row), flush=True)
            elif (index + 1) % 100 == 0:
                print(
                    json.dumps({"skeletons": index + 1, "counts": dict(totals)}),
                    flush=True,
                )
    print(json.dumps({"skeletons": len(atlas), "counts": dict(totals)}), flush=True)
    return int(totals["covered labels"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
