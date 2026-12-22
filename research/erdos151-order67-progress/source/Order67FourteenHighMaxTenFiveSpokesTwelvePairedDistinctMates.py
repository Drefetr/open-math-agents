"""Independence-twelve replay of the one-pair, three-distinct-mates case."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFiveSpokesPairDouble as base
import Order67FourteenHighMaxTenFiveSpokesPairDistinct as distinct
from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from order67_ten_eight_replay.projection import has_high_family


class Projection(HighProjection):
    def __init__(self, adjacency, caps):
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None or source == -1:
            return rows
        if source >= base.SIZE:
            return tuple(
                r for r in rows if (r.n, r.support.bit_count()) in ((11, 5), (12, 7))
            )
        if (self.degrees[source], low) == (3, 7):
            return tuple(
                r
                for r in rows
                if r.n == 12
                and r.support.bit_count() == 7
                and (r.support & base.W).bit_count() in (3, 4)
            )
        return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--graphs", type=int, default=0)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument(
        "--atlas", type=Path, help="Optional JSONL from the isolated double-mate replay"
    )
    args = p.parse_args()
    stage = Counter()
    t = perf_counter()
    if args.atlas:
        records = [
            json.loads(line)
            for line in args.atlas.read_text(encoding="utf8").splitlines()
        ]
        assert len(records) == 1897 and [r["atlas index"] for r in records] == list(
            range(1897)
        )
        atlas = tuple(tuple(r["graph"]) for r in records)
        assert len(set(atlas)) == 1897
    else:
        atlas = distinct.triangle_free_atlas(base.SIZE)
    print("atlas", len(atlas), "seconds", round(perf_counter() - t, 1), flush=True)
    assert len(atlas) == 1897
    selected = atlas[args.start : (args.start + args.graphs if args.graphs else None)]
    with args.output.open("w", encoding="utf8") as out:
        for index, graph in enumerate(selected, args.start):
            for daughters in distinct.daughter_placements(graph):
                stage["geometries"] += 1
                degrees = tuple(
                    row.bit_count() + d for row, d in zip(graph, daughters, strict=True)
                )
                caps = tuple(min(7, 10 - h) for h in degrees)
                if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
                    continue
                stage["grade ten possible"] += 1
                adj, _, cuts = base.support_parameters(graph, daughters, caps, degrees)
                local = base.top_domains(adj, cuts, (), 0)
                if not all(local.values()):
                    continue
                stage["all local"] += 1
                good = base.MARKS | base.mask(
                    i
                    for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                    if (h + c, c) in base.GOOD_TYPES
                )
                if not has_high_family(local, good):
                    continue
                stage["upper local family"] += 1
                shape = Projection(adj, caps)
                lows = caps + base.MARK_LOWS
                maxima = rows_for(shape, -1, lows, shape.sums(lows))
                if not maxima:
                    continue
                stage["max available"] += 1
                local_global = local | {
                    14: tuple((r.support, 12, 0, r.low_excess, 0) for r in maxima)
                }
                if not has_high_family(local_global, good):
                    continue
                stage["upper joint"] += 1
                domains = tuple(
                    tuple(range(max(0, 6 - h), c + 1))
                    for h, c in zip(degrees, caps, strict=True)
                )
                refined = tight_domains(shape, domains, base.MARK_LOWS, (9, 10, 11, 12))
                if not refined:
                    continue
                stage["refined"] += 1
                print(
                    json.dumps(
                        {
                            "refined candidate": index,
                            "graph": graph,
                            "daughters": daughters,
                            "caps": caps,
                            "domains": refined,
                        }
                    ),
                    file=out,
                    flush=True,
                )
                if not any(
                    h + max(domain) == 10
                    for h, domain in zip(degrees, refined, strict=True)
                ):
                    Projection.patterns.cache_clear()
                    HighProjection.patterns.cache_clear()
                    continue
                for label in product(*refined):
                    if not any(
                        h + c == 10 for h, c in zip(degrees, label, strict=True)
                    ):
                        continue
                    stage["grade ten exact assignments"] += 1
                    sums = shape.sums(label + base.MARK_LOWS)
                    failed = [
                        i
                        for i, (h, c) in enumerate(zip(degrees, label, strict=True))
                        if h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                    ]
                    if failed:
                        print(
                            json.dumps(
                                {
                                    "failed exact label": index,
                                    "label": label,
                                    "failed": failed,
                                }
                            ),
                            file=out,
                            flush=True,
                        )
                        continue
                    stage["exact local labels"] += 1
                    record = (graph, daughters, 1, 0, label)

                    def rank(source, row):
                        if source == -1:
                            return True
                        if source >= 9:
                            return (row.order, row.support.bit_count()) in (
                                (11, 5),
                                (12, 7),
                            )
                        if (degrees[source], label[source]) == (3, 7):
                            return (
                                row.order == 12
                                and row.support.bit_count() == 7
                                and (row.support & base.W).bit_count() in (3, 4)
                            )
                        return True

                    ok, _, stats = overlap_search(
                        record,
                        independence=12,
                        row_filter=rank,
                        low_good_types=base.GOOD_TYPES,
                    )
                    if ok:
                        stage["exact joint labels"] += 1
                        item = {
                            "index": index,
                            "graph": graph,
                            "daughters": daughters,
                            "label": label,
                            "stats": stats,
                        }
                        print(json.dumps(item), file=out, flush=True)
                        print("SURVIVOR", json.dumps(item), flush=True)
                Projection.patterns.cache_clear()
                HighProjection.patterns.cache_clear()
            if (index + 1) % 20 == 0:
                print(
                    json.dumps(
                        {
                            "checkpoint": index + 1,
                            "stage": stage,
                            "seconds": round(perf_counter() - t, 1),
                        }
                    ),
                    file=out,
                    flush=True,
                )
                print(
                    "progress",
                    index + 1,
                    dict(stage),
                    "seconds",
                    round(perf_counter() - t, 1),
                    flush=True,
                )
        result = {
            "first": args.start,
            "count": len(selected),
            "stage": stage,
            "seconds": round(perf_counter() - t, 1),
        }
        print(json.dumps(result), file=out, flush=True)
        print("DONE", json.dumps(result), flush=True)
    return int(stage["exact joint labels"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
