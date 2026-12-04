"""Independence-twelve replay of the one-isolate, one-pair distinct-mate case."""

import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path

import Order67FourteenHighMaxTenFiveSpokesPairOneIsolate as base
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search


class Projection(base.HighProjection):
    @cache
    def patterns(self, source, low):
        options = super().patterns(source, low)
        if source is None or source == -1:
            return options
        return tuple(
            row
            for row in options
            if base.required_rank(source, self.degrees[source], low, row.n, row.support)
        )


def replay_graph(graph, index):
    counts = Counter()
    results = []
    supports = []
    for selected in base.independent_masks(graph, base.NONMARKS):
        if selected.bit_count() not in (3, 4):
            continue
        outside = tuple(base.vertices(base.NONMARKS ^ selected))
        supports.append(
            (
                selected,
                tuple(base.vertices(selected)),
                outside,
                tuple((graph[i] & selected).bit_count() for i in outside),
            )
        )
    for attachments, degrees, _ in base.distinct_mates(graph):
        counts["attachment orbits"] += 1
        caps = tuple(min(7, 10 - h) for h in degrees)
        adjacency = base.explicit_adjacency(graph, attachments, 1) + (0,)
        labels = caps + base.MARK_LOWS
        grades = tuple(
            row.bit_count() + c for row, c in zip(adjacency, labels, strict=True)
        )
        leaves = base.leaf_options(adjacency, grades, labels, supports)
        if not all(leaves.values()):
            continue
        counts["upper leaf family"] += 1
        if not base.has_high_family(leaves, base.MARKS):
            continue
        counts["upper overlap"] += 1
        shape = Projection(adjacency, 12, isolate_count=0, upper_lows=labels)
        try:
            ranges = tuple(
                tuple(range(max(0, 6 - h), c + 1))
                for h, c in zip(degrees, caps, strict=True)
            )
            sources = (*base.LEAVES, base.ISOLATE)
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

                record = graph, attachments, 1, 1, label
                status, _, stats = overlap_search(
                    record,
                    independence=12,
                    row_filter=rank_filter,
                    low_good_types=base.GOOD_TYPES,
                )
                if status:
                    counts["joint labels"] += 1
                    results.append(
                        {"attachments": attachments, "lows": label, "search": stats}
                    )
        finally:
            Projection.patterns.cache_clear()
            base.HighProjection.patterns.cache_clear()
    return {
        "atlas index": index,
        "graph": graph,
        "counts": dict(counts),
        "survivors": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    totals = Counter()
    atlas = base.triangle_free_atlas(9)
    assert len(atlas) == 1897
    with args.output.open("w", encoding="utf-8") as output:
        for index, graph in enumerate(atlas):
            record = replay_graph(graph, index)
            totals.update(record["counts"])
            print(json.dumps(record), file=output, flush=True)
            if record["survivors"]:
                print(json.dumps(record), flush=True)
            elif (index + 1) % 100 == 0:
                print(
                    json.dumps({"skeletons": index + 1, "counts": dict(totals)}),
                    flush=True,
                )
    print(json.dumps({"skeletons": len(atlas), "counts": dict(totals)}), flush=True)
    return int(totals["joint labels"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
