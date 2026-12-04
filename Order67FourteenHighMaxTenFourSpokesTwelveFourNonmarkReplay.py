"""Conditional four-nonmark census once the other four leaf ranks are excluded."""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFourSpokesDistinctMates as base
import Order67FourteenHighMaxTenFourSpokesTwelveAttachedDoubleMate as twelve
from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67TerminalScreen import vertices

MARK_LOWS = (8,) * 4
GOOD = ((9, 7), (10, 6), (10, 7))


def necessary_leaf_family(graph, daughters, fixed, counts):
    mates = tuple(i for i, d in enumerate(daughters) if d)
    unattached = tuple(i for i, d in enumerate(daughters) if not d)
    degrees = tuple(
        row.bit_count() + d for row, d in zip(graph, daughters, strict=True)
    )
    caps = fixed + tuple(min(7, 10 - h) for h in degrees[4:])
    grade = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    if max(grade) < 10:
        return False
    good = base.mask(i for i, c in enumerate(caps) if (grade[i], c) in GOOD)
    triples = []
    for triple in combinations(unattached, 3):
        support = base.mask(triple)
        if any(graph[i] & support for i in triple):
            continue
        triples.append(
            (support, sum(grade[i] for i in triple), sum(8 - caps[i] for i in triple))
        )
    rows = {}
    for mate in mates:
        local = []
        for triple, grade_three, deficit_three in triples:
            if mate == 0 and triple != 14:
                continue
            if graph[mate] & triple:
                continue
            grade_total = grade_three + grade[mate]
            deficit = deficit_three + 8 - caps[mate]
            if grade_total < 36 or deficit > 6:
                continue
            support = triple | (1 << mate)
            incident = tuple(
                (graph[i] & support).bit_count() + daughters[i]
                for i in vertices(base.W ^ support)
            )
            if deficit + sum(max(0, 2 - q) for q in incident) > 6:
                continue
            allowance = grade_total - 36 - sum(max(0, q - 2) for q in incident)
            if allowance >= 0:
                local.append((support, allowance))
        if not local:
            return False
        rows[mate] = local
    counts["all upper four-W leaf rows"] += 1

    def family(remaining, selected):
        if not remaining:
            return True
        for support, allowance in rows[remaining[0]]:
            if all(
                (support & previous & good).bit_count() <= 1 + min(allowance, other)
                for previous, other in selected
            ):
                if family(remaining[1:], (*selected, (support, allowance))):
                    return True
        return False

    return family(tuple(sorted(mates, key=lambda m: len(rows[m]))), ())


def exact(graph, daughters, root, fixed, counts):
    case = graph, daughters, 12, root, fixed
    top = twelve.top(case, counts, audit=False)
    if top is None:
        return None
    shape, caps, _, _ = top
    degrees = tuple(shape.degrees[:10])
    initial = tuple(
        (c,) if i < len(fixed) else tuple(range(max(0, 6 - h), c + 1))
        for i, (h, c) in enumerate(zip(degrees, caps, strict=True))
    )
    sources = (10, 11, 12, 13)
    domains = tight_domains(shape, initial, MARK_LOWS, sources)
    if not domains or not any(
        h + max(domain) == 10 for h, domain in zip(degrees, domains, strict=True)
    ):
        return {"refined": False}
    counts["refined shape"] += 1
    results = []
    for label in supported_labels(shape, degrees, domains, sources):
        if not any(h + c == 10 for h, c in zip(degrees, label, strict=True)):
            continue
        counts["exact labels"] += 1
        lows = label + MARK_LOWS

        def row_filter(i, row):
            if i == -1:
                return True
            if i >= 10 and (
                row.order,
                row.support.bit_count(),
                (row.support & base.W).bit_count(),
            ) != (12, 7, 4):
                return False
            return twelve.base.required_rank(
                i, shape.degrees[i], lows[i], row.order, row.support, 12, root
            )

        record = graph, daughters, 0, 0, label
        joint, _, search = overlap_search(
            record, independence=12, row_filter=row_filter, low_good_types=GOOD
        )
        item = {"label": label, "joint": joint, "search": search}
        if joint:
            counts["exact joint"] += 1
            covered, required, search = overlap_search(
                record,
                independence=12,
                row_filter=row_filter,
                low_good_types=GOOD,
                coverage=True,
            )
            item.update(covered=covered, required=required, coverage_search=search)
            counts["coverage"] += covered
        results.append(item)
    return {"refined": True, "results": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cuts", type=Path)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--limit-cuts", type=int, default=0)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assert 0 <= args.shard < args.shards
    counts = Counter()
    start = perf_counter()
    with args.output.open("w", encoding="utf-8") as output:
        for index, line in enumerate(
            args.cuts.read_text(encoding="utf-8").splitlines()
        ):
            item = json.loads(line)
            if "cut" not in item or index % args.shards != args.shard:
                continue
            counts["cuts"] += 1
            graph_keys = set()
            colors = tuple(tuple(color) for color in item["colors"])
            daughters = tuple(item["daughters"])
            fixed = tuple(item["fixed"])
            for graph in base.completions(tuple(item["cut"]), 4, -1):
                counts["triangle-free completions"] += 1
                key = base.canonical(graph, labels=colors)
                if key in graph_keys:
                    continue
                graph_keys.add(key)
                counts["rooted geometries"] += 1
                if not necessary_leaf_family(graph, daughters, fixed, counts):
                    continue
                counts["upper four-W leaf family"] += 1
                try:
                    result = exact(graph, daughters, item["root"], fixed, counts)
                    if result is not None:
                        print(
                            json.dumps(
                                {
                                    "cut index": index,
                                    "graph": graph,
                                    "daughters": daughters,
                                    "root": item["root"],
                                    "fixed": fixed,
                                    **result,
                                }
                            ),
                            file=output,
                            flush=True,
                        )
                finally:
                    twelve.clear()
            if counts["cuts"] % 200 == 0:
                report = {
                    "checkpoint": index,
                    "counts": counts,
                    "seconds": round(perf_counter() - start, 2),
                }
                print(json.dumps(report), file=output, flush=True)
                print(json.dumps(report), flush=True)
            if args.limit_cuts and counts["cuts"] >= args.limit_cuts:
                break
        report = {"counts": counts, "seconds": round(perf_counter() - start, 2)}
        print(json.dumps(report), file=output, flush=True)
        print(json.dumps(report), flush=True)
    return int(counts["coverage"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
