"""Independence-twelve replay of the one-pair double-mate XI geometries."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import product, permutations
from pathlib import Path

import Order67FourteenHighMaxTenFiveSpokesPairDouble as base
from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains, basic_options
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search, rows_for
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from order67_ten_eight_replay.projection import has_high_family


class Projection(HighProjection):
    def __init__(self, adjacency, caps, root):
        self.root = root
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source is None or source == -1:
            return rows
        if source >= base.SIZE:
            if source == base.SIZE:
                return tuple(
                    row
                    for row in rows
                    if (row.n, row.support.bit_count(), row.support & base.W)
                    == (11, 5, self.root)
                )
            return tuple(
                row
                for row in rows
                if (row.n, row.support.bit_count()) in ((11, 5), (12, 7))
            )
        if (self.degrees[source], low) == (3, 7):
            return tuple(
                row
                for row in rows
                if row.n == 12
                and row.support.bit_count() == 7
                and (row.support & base.W).bit_count() in (3, 4)
            )
        return rows


def diagnose(shape, domains):
    steps = []
    while True:
        sums = shape.sums(tuple(map(max, domains)) + base.MARK_LOWS)
        level = basic_options(shape, sums, (9, 11, 12))
        if level < 3:
            steps.append({"basic_options": level})
            return steps
        refined = tuple(
            tuple(
                c
                for c in domain
                if h + c == 6 or shape.possible(shape.patterns(i, c), sums)
            )
            for i, (h, domain) in enumerate(zip(shape.degrees, domains))
        )
        steps.append({"domains": refined})
        if not all(refined) or refined == domains:
            return steps
        domains = refined


def independent_key(graph, daughters):
    colors = tuple((d, i < 4) for i, d in enumerate(daughters))
    groups = tuple(
        tuple(i for i, c in enumerate(colors) if c == color)
        for color in sorted(set(colors))
    )
    return min(
        tuple(
            sum(1 << j for j, y in enumerate(order) if graph[x] & (1 << y))
            for x in order
        )
        for group_order in product(*(tuple(permutations(g)) for g in groups))
        for order in (sum(group_order, ()),)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    output = parser.parse_args().output
    census = Counter()
    stage = Counter()
    keys = set()
    with output.open("w", encoding="utf8") as out:
        for index, (graph, daughters, root) in enumerate(
            base.double_geometries(census)
        ):
            key = independent_key(graph, daughters)
            assert key not in keys, (index, graph)
            keys.add(key)
            degrees = tuple(
                row.bit_count() + d for row, d in zip(graph, daughters, strict=True)
            )
            caps = tuple(min(7, 10 - h) for h in degrees)
            adj, _, cuts = base.support_parameters(graph, daughters, caps, degrees)
            forced = tuple(i for i in base.vertices(root) if degrees[i] == 3)
            local = base.top_domains(adj, cuts, forced, root)
            shape = Projection(adj, caps, root)
            sums = shape.sums(caps + base.MARK_LOWS)
            for source, rows in local.items():
                generic = rows_for(shape, source, caps + base.MARK_LOWS, sums)
                direct = {(s, n, a, slots) for s, n, _, a, slots in rows}
                expected = {
                    (r.support, r.order, r.low_excess, r.slots) for r in generic
                }
                assert direct == expected, (
                    index,
                    source,
                    len(direct),
                    len(expected),
                    direct - expected,
                    expected - direct,
                )
            stage["centered rows audited"] += 1
            if not all(local.values()):
                continue
            stage["all local rows"] += 1
            good = base.MARKS | base.mask(
                i
                for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
                if (h + c, c) in base.GOOD_TYPES
            )
            if not has_high_family(local, good):
                continue
            stage["upper local family"] += 1
            lows = caps + base.MARK_LOWS
            maxima = rows_for(shape, -1, lows, shape.sums(lows))
            if not maxima:
                continue
            stage["max available"] += 1
            domains = local | {
                14: tuple((r.support, 12, 0, r.low_excess, 0) for r in maxima)
            }
            if not has_high_family(domains, good):
                continue
            stage["upper joint"] += 1
            initial = tuple(
                (caps[i],)
                if root & (1 << i)
                else tuple(range(max(0, 6 - h), caps[i] + 1))
                for i, h in enumerate(degrees)
            )
            refined = tight_domains(shape, initial, base.MARK_LOWS, (9, 11, 12))
            if not refined:
                print(
                    json.dumps(
                        {
                            "index": index,
                            "graph": graph,
                            "daughters": daughters,
                            "caps": caps,
                            "refined": False,
                            "reason": diagnose(shape, initial),
                        }
                    ),
                    file=out,
                    flush=True,
                )
                continue
            stage["refined"] += 1
            for label in product(*refined):
                if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
                    continue
                full = label + base.MARK_LOWS
                sums = shape.sums(full)
                if any(
                    h + c > 6 and not shape.possible(shape.patterns(i, c), sums)
                    for i, (h, c) in enumerate(zip(degrees, label, strict=True))
                ):
                    continue
                stage["exact local labels"] += 1
                record = (graph, daughters, 1, 0, label)

                def row_filter(source, row):
                    if source == -1:
                        return True
                    if source == 9:
                        return (
                            row.order,
                            row.support.bit_count(),
                            row.support & base.W,
                        ) == (11, 5, root)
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
                    row_filter=row_filter,
                    low_good_types=base.GOOD_TYPES,
                )
                if ok:
                    stage["exact joint labels"] += 1
                    entry = {
                        "index": index,
                        "graph": graph,
                        "daughters": daughters,
                        "label": label,
                        "stats": stats,
                    }
                    print(json.dumps(entry), file=out, flush=True)
                    print("SURVIVOR", json.dumps(entry), flush=True)
            Projection.patterns.cache_clear()
            HighProjection.patterns.cache_clear()
            if index % 10 == 0:
                print("progress", index, dict(stage), flush=True)
        print(json.dumps({"geometry": census, "stage": stage}), file=out, flush=True)
    print("DONE", dict(census), dict(stage), flush=True)
    return int(stage["exact joint labels"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
