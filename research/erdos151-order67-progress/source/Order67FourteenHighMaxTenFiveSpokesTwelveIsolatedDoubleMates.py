"""Replay the two double mates and one isolate using maximum XII rows."""

import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path

import Order67FourteenHighMaxTenFiveSpokesTwoDoubleMates as base


class Projection(base.HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is None or source == -1:
            return options
        return tuple(
            option
            for option in options
            if base.rank_allowed(
                source, self.degrees[source], low, option.n, option.support
            )
        )


def graph_pass(graph, atlas_index):
    counts = Counter()
    survivors = []
    supports = base.independent_supports(graph)
    for attachments, degrees, a, b in base.double_mates(graph):
        counts["attachment orbits"] += 1
        if max(degrees) < 3:
            continue
        caps = tuple(min(7, 10 - h) for h in degrees)
        leaves = base.leaf_options(caps, a, b, supports)
        if not all(leaves.values()):
            continue
        counts["upper leaf family"] += 1
        if not base.has_high_family(leaves, base.MARKS):
            continue
        counts["upper overlap"] += 1
        adjacency = base.explicit_adjacency(graph, attachments, 0) + (0,)
        shape = Projection(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )
        try:
            ranges = tuple(
                tuple(range(max(0, 6 - h), c + 1))
                for h, c in zip(degrees, caps, strict=True)
            )
            domains = base.tight_domains(
                shape, ranges, base.MARK_LOWS, (*base.LEAVES, base.ISOLATE)
            )
            if not domains or not any(
                h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)
            ):
                continue
            counts["refined geometry"] += 1
            for label in base.supported_labels(
                shape, degrees, domains, (*base.LEAVES, base.ISOLATE)
            ):
                if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                    continue
                counts["exact labels"] += 1
                lows = label + base.MARK_LOWS

                def rank_filter(source, row):
                    return base.rank_allowed(
                        source,
                        adjacency[source].bit_count(),
                        lows[source],
                        row.order,
                        row.support,
                    )

                record = graph, attachments, 0, 1, label
                status, _, details = base.overlap_search(
                    record,
                    independence=12,
                    row_filter=rank_filter,
                    low_good_types=base.GOOD_TYPES,
                )
                if status:
                    counts["joint labels"] += 1
                    survivors.append(
                        {"attachments": attachments, "lows": label, "search": details}
                    )
        finally:
            Projection.patterns.cache_clear()
            base.HighProjection.patterns.cache_clear()
    return {
        "atlas index": atlas_index,
        "graph": graph,
        "counts": dict(counts),
        "survivors": survivors,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    totals = Counter()
    atlas = base.triangle_free_atlas(base.N)
    assert len(atlas) == 1897
    with args.output.open("w", encoding="utf-8") as output:
        for index, graph in enumerate(atlas):
            result = graph_pass(graph, index)
            totals.update(result["counts"])
            print(json.dumps(result), file=output, flush=True)
            if result["survivors"]:
                print(json.dumps(result), flush=True)
            elif (index + 1) % 100 == 0:
                print(
                    json.dumps({"skeletons": index + 1, "counts": dict(totals)}),
                    flush=True,
                )
    print(json.dumps({"skeletons": len(atlas), "counts": dict(totals)}), flush=True)
    return int(totals["joint labels"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
