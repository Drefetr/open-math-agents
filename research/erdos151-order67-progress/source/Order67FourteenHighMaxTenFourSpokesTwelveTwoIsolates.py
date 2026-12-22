"""Rooted T cuts for two isolates/two distinct daughters, with maximum XII."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFourSpokesTwoIsolates as base
from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenTenEightSpokes import rows_for, overlap_search
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from order67_ten_eight_replay.projection import has_high_family


class Projection(HighProjection):
    def __init__(self, adj, caps, root):
        self.root = root
        super().__init__(adj, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS)

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None or source == -1:
            return rows
        return tuple(
            r
            for r in rows
            if base.required_rank(
                source, self.degrees[source], low, r.n, r.support, self.root
            )
        )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    cuts = Counter()
    stage = Counter()
    t = perf_counter()
    with args.output.open("w", encoding="utf8") as out:
        for index, (graph, daughters, root, fixed_lows, kind) in enumerate(
            base.geometries(cuts)
        ):
            if args.limit and index >= args.limit:
                break
            stage["geometries"] += 1
            adj = base.explicit_adjacency(graph, daughters, 0) + (0, 0)
            degrees = tuple(row.bit_count() for row in adj[: base.SIZE])
            fixed = {**dict(enumerate(fixed_lows)), base.SOURCE: 7}
            caps = tuple(fixed.get(i, min(7, 10 - h)) for i, h in enumerate(degrees))
            supports = tuple(base.support_shapes(graph, adj))
            failed = False
            while True:
                _, terminals = base.parameters(adj, degrees, caps, supports)
                trows = {
                    i: tuple(base.rows_at(adj, terminals, i, root, t=True))
                    for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                    if (h, c) == (3, 7)
                }
                if any(not trows[i] for i in trows if i in fixed):
                    stage["missing fixed T"] += 1
                    failed = True
                    break
                drop = tuple(i for i, rows in trows.items() if not rows)
                if not drop:
                    break
                caps = tuple(6 if i in drop else c for i, c in enumerate(caps))
            if failed:
                continue
            leaves = {
                i: tuple(base.rows_at(adj, terminals, i, root)) for i in base.LEAVES
            }
            if not all(leaves.values()):
                stage["missing leaf"] += 1
                continue
            local = {**leaves, **{i: r for i, r in trows.items() if i in fixed}}
            good = base.MARKS | base.mask(
                i
                for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                if (h + c, c) in base.GOOD_TYPES
            )
            if not has_high_family(local, good):
                stage["no centered family"] += 1
                print(
                    json.dumps(
                        {
                            "no centered family": index,
                            "graph": graph,
                            "daughters": daughters,
                            "root": root,
                            "fixed": fixed_lows,
                            "caps": caps,
                            "row counts": {i: len(r) for i, r in local.items()},
                        }
                    ),
                    file=out,
                    flush=True,
                )
                continue
            stage["upper centered"] += 1
            shape = Projection(adj, caps, root)
            lows = caps + base.MARK_LOWS
            maxima = rows_for(shape, -1, lows, shape.sums(lows))
            if not maxima:
                stage["no maximum"] += 1
                continue
            combined = local | {
                14: tuple((r.support, 12, 0, r.low_excess, 0) for r in maxima)
            }
            if not has_high_family(combined, good):
                stage["no global family"] += 1
                continue
            stage["upper joint"] += 1
            domains = tuple(
                (fixed[i],) if i in fixed else tuple(range(max(0, 6 - h), caps[i] + 1))
                for i, h in enumerate(degrees)
            )
            refined = tight_domains(shape, domains, base.MARK_LOWS, base.LEAVES)
            if not refined:
                continue
            stage["refined"] += 1
            print(
                json.dumps(
                    {
                        "index": index,
                        "kind": kind,
                        "graph": graph,
                        "daughters": daughters,
                        "root": root,
                        "fixed": fixed_lows,
                        "caps": caps,
                        "domains": refined,
                    }
                ),
                file=out,
                flush=True,
            )
            for label in product(*refined):
                if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                    continue
                sums = shape.sums(label + base.MARK_LOWS)
                if any(
                    h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                    for i, (h, c) in enumerate(zip(degrees, label, strict=True))
                ):
                    continue
                stage["exact local labels"] += 1
                record = (graph, daughters, 0, 2, label)

                def rank(source, row):
                    return source == -1 or base.required_rank(
                        source,
                        degrees[source] if source < 10 else adj[source].bit_count(),
                        label[source] if source < 10 else 8,
                        row.order,
                        row.support,
                        root,
                    )

                ok, _, stats = overlap_search(
                    record,
                    independence=12,
                    row_filter=rank,
                    low_good_types=base.GOOD_TYPES,
                )
                if ok:
                    stage["exact joint"] += 1
                    item = {
                        "index": index,
                        "graph": graph,
                        "daughters": daughters,
                        "root": root,
                        "label": label,
                        "stats": stats,
                    }
                    print(json.dumps({"survivor": item}), file=out, flush=True)
                    print("SURVIVOR", json.dumps(item), flush=True)
            Projection.patterns.cache_clear()
            HighProjection.patterns.cache_clear()
            if (index + 1) % 100 == 0:
                print(
                    "progress",
                    index + 1,
                    dict(stage),
                    "seconds",
                    round(perf_counter() - t, 1),
                    flush=True,
                )
        print(
            json.dumps(
                {
                    "cut counts": cuts,
                    "stage": stage,
                    "seconds": round(perf_counter() - t, 1),
                }
            ),
            file=out,
            flush=True,
        )
    print(
        "DONE",
        dict(cuts),
        dict(stage),
        "seconds",
        round(perf_counter() - t, 1),
        flush=True,
    )
    return int(stage["exact joint"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
