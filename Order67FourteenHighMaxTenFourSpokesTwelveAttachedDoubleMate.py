"""Four attached marks with daughter multiplicities two, one, one at α=12."""

import argparse
import json
from collections import Counter
from functools import cache
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFourSpokesAttachedDoubleMate as base


class Projection(base.HighProjection):
    def __init__(self, adjacency, caps, root_order, root):
        self.root_order = root_order
        self.root = root
        super().__init__(
            adjacency, 12, isolate_count=0, upper_lows=caps + base.MARK_LOWS
        )

    @cache
    def patterns(self, source, low):
        rows = super().patterns(source, low)
        if source in (None, -1):
            return rows
        return tuple(
            r
            for r in rows
            if base.required_rank(
                source,
                self.degrees[source],
                low,
                r.n,
                r.support,
                self.root_order,
                self.root,
            )
        )


def terminals(adj, degrees, caps, supports):
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    for s, width, inside, _, barred in supports:
        deficit = sum(8 - caps[x] for x in inside)
        grade_w = sum(grades[x] for x in inside)
        for k, order, floor, cap in base.RANKS.get(width, ()):
            if deficit > cap or grade_w + 9 * k < floor:
                continue
            for marks in base.MARK_CHOICES[k]:
                if marks & barred:
                    continue
                support = s | marks
                crossings = tuple(
                    (adj[x] & support).bit_count()
                    for x in base.vertices(base.FULL ^ support)
                )
                e = sum(max(0, q - 2) for q in crossings)
                shortage = sum(max(0, 2 - q) for q in crossings)
                yield support, order, grade_w + 9 * k, deficit + shortage, e


def direct_maxima(shape, lows):
    results = {}
    for support in base.independent_masks(shape.adj, base.FULL):
        t = support.bit_count()
        if t > 12:
            continue
        chosen = tuple(base.vertices(support))
        grade = sum(shape.degrees[x] + lows[x] for x in chosen)
        d = sum(8 - lows[x] for x in chosen)
        crossing = tuple(
            (shape.adj[x] & support).bit_count()
            for x in base.vertices(base.FULL ^ support)
        )
        q = sum(max(0, 2 - c) for c in crossing)
        e = sum(max(0, c - 2) for c in crossing)
        raw = 5 * (12 - t) + grade - e - 84
        assert raw == t + 4 - d - q
        if raw >= 0:
            results[support] = raw
    return results


def audit_round(shape, caps, choices, counts):
    lows = caps + base.MARK_LOWS
    sums = shape.sums(lows)
    max_rows = {r.support: r.low_excess for r in base.rows_for(shape, -1, lows, sums)}
    assert max_rows == direct_maxima(shape, lows)
    for x, rows in choices.items():
        expected = {
            (r.support, r.order, r.low_excess, r.slots)
            for r in base.rows_for(shape, x, lows, sums)
        }
        actual = {(s, n, e, m) for s, n, _, e, m in rows}
        assert expected == actual, (
            shape.adj,
            caps,
            x,
            expected - actual,
            actual - expected,
        )
    counts["direct audit rounds"] += 1
    counts["audited centered options"] += sum(
        len(options) for options in choices.values()
    )
    counts["audited maximum options"] += len(max_rows)


def clear():
    Projection.patterns.cache_clear()
    base.HighProjection.patterns.cache_clear()


def top(case, counts, audit):
    graph, daughters, root_order, root, fixed_lows = case
    adj = base.explicit_adjacency(graph, daughters, 0)
    degrees = tuple(row.bit_count() for row in adj[: base.SIZE])
    fixed, caps = base.fixed_caps(degrees, fixed_lows)
    if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
        counts["no grade ten"] += 1
        return None
    supports = tuple(base.support_shapes(graph, adj))
    removed = []
    while True:
        cuts = tuple(terminals(adj, degrees, caps, supports))
        sources = base.LEAVES + tuple(
            x
            for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
            if (h, c) == (3, 7)
        )
        rows = {
            x: tuple(base.rows_at(adj, cuts, x, root_order, root, t=x < base.SIZE))
            for x in sources
        }
        if audit:
            audit_round(Projection(adj, caps, root_order, root), caps, rows, counts)
            clear()
        if any(not options for x, options in rows.items() if x in fixed):
            counts["missing pinned T row"] += 1
            return None
        if any(not rows[x] for x in base.LEAVES):
            counts["missing leaf"] += 1
            return None
        bad = tuple(x for x, options in rows.items() if x < base.SIZE and not options)
        if not bad:
            break
        removed.append(bad)
        counts["T deletions"] += len(bad)
        caps = tuple(6 if x in bad else c for x, c in enumerate(caps))
        if not any(h + c == 10 for h, c in zip(degrees, caps, strict=True)):
            counts["lost grade ten"] += 1
            return None
    counts["all upper centered ranks"] += 1
    required = {
        x: options for x, options in rows.items() if x in base.LEAVES or x in fixed
    }
    good = base.MARKS | base.mask(
        x
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
        if (h + c, c) in base.GOOD_TYPES
    )
    if not base.has_high_family(required, good):
        counts["no upper centered family"] += 1
        return None
    shape = Projection(adj, caps, root_order, root)
    lows = caps + base.MARK_LOWS
    sums = shape.sums(lows)
    maxima = {r.support: r.low_excess for r in base.rows_for(shape, -1, lows, sums)}
    if not maxima:
        counts["no maximum XII"] += 1
        return None
    with_maximum = required | {14: tuple((s, 12, 0, e, 0) for s, e in maxima.items())}
    if not base.has_high_family(with_maximum, good):
        counts["no upper maximum family"] += 1
        return None
    counts["upper joint family"] += 1
    return shape, caps, removed, len(maxima)


def exact(case, shape, caps, counts):
    graph, daughters, root_order, root, fixed_lows = case
    degrees = shape.degrees[: base.SIZE]
    initial = tuple(
        (c,) if x < len(fixed_lows) else tuple(range(max(0, 6 - h), c + 1))
        for x, (h, c) in enumerate(zip(degrees, caps, strict=True))
    )
    domains = base.tight_domains(shape, initial, base.MARK_LOWS, base.LEAVES)
    if not domains or not any(
        h + max(d) == 10 for h, d in zip(degrees, domains, strict=True)
    ):
        return []
    counts["refined"] += 1
    outcomes = []
    for label in base.supported_labels(shape, degrees, domains, base.LEAVES):
        if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
            continue
        counts["exact labels"] += 1
        lows = label + base.MARK_LOWS

        def row_filter(source, row):
            return source == -1 or base.required_rank(
                source,
                shape.degrees[source],
                lows[source],
                row.order,
                row.support,
                root_order,
                root,
            )

        fixed = (graph, daughters, 0, 0, label)
        accepted, _, detail = base.overlap_search(
            fixed,
            independence=12,
            row_filter=row_filter,
            low_good_types=base.GOOD_TYPES,
        )
        outcome = {"labels": label, "high joint": accepted, "search": detail}
        if accepted:
            counts["exact joint"] += 1
            covered, pairs, detail = base.overlap_search(
                fixed,
                independence=12,
                coverage=True,
                row_filter=row_filter,
                low_good_types=base.GOOD_TYPES,
            )
            outcome.update(
                {
                    "coverage": covered,
                    "required pairs": pairs,
                    "coverage search": detail,
                }
            )
            counts["coverage SAT"] += covered
        outcomes.append(outcome)
    return outcomes


def run(ranks, output, audit_size):
    total = Counter()
    with output.open("w", encoding="utf-8") as out:
        for rank in ranks:
            start = perf_counter()
            generated = Counter()
            counts = Counter()
            for index, case in enumerate(base.geometries(rank, generated)):
                result = top(case, counts, audit_size < 0 or index < audit_size)
                if result is not None:
                    shape, caps, removed, max_options = result
                    labels = exact(case, shape, caps, counts)
                    item = {
                        "rank": rank,
                        "index": index,
                        "graph": case[0],
                        "daughters": case[1],
                        "root order": case[2],
                        "root support": case[3],
                        "pinned lows": case[4],
                        "caps": caps,
                        "T deletions": removed,
                        "maxima": max_options,
                        "labels": labels,
                    }
                    print(json.dumps(item), file=out, flush=True)
                    if any(x.get("high joint", False) for x in labels):
                        print(json.dumps(item), flush=True)
                    if counts["coverage SAT"]:
                        return False
                clear()
                if (index + 1) % 5000 == 0:
                    print(
                        rank,
                        index + 1,
                        dict(counts),
                        round(perf_counter() - start, 3),
                        flush=True,
                    )
            assert dict(generated) == base.EXPECTED[rank][0], generated
            total.update(counts)
            report = {
                "rank": rank,
                "rooted census": generated,
                "counts": counts,
                "seconds": round(perf_counter() - start, 3),
            }
            print(json.dumps(report), file=out, flush=True)
            print(json.dumps(report), flush=True)
        print(json.dumps({"totals": total}), file=out, flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rank", action="append", choices=("xi5", "xii6", "xi", "xii7"), required=True
    )
    parser.add_argument("--audit-size", type=int, default=8)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raise SystemExit(0 if run(args.rank, args.output, args.audit_size) else 1)
