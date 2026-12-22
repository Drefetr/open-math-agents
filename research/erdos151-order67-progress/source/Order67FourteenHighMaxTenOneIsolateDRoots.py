"""Replay the rooted (10,6) census for the sole isolate at independence twelve.

The ranks XI0 and XI1 omit and select the isolate, respectively. XII
always selects it. The recorded survivor labels pass the high projection
only and supply the input to the subsequent low-incidence replay.

An unfiltered replay verifies the full receipt. Use --verify-receipt to
verify a previously generated JSONL receipt without rerunning the census.
"""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import bipartite_cuts, finish_cuts
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import column_masks
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices


SIZE = 13
W = (1 << SIZE) - 1
J = 1 << SIZE
D, R, T = (10, 6), (9, 7), (10, 7)
# order, number of chosen W, mark count, minimum W grade, extra budget
RANKS = {"XI0": (11, 6, 0, 56, 2), "XI1": (11, 5, 1, 48, 5), "XII": (12, 7, 1, 62, 1)}
EXPECTED_PROFILES = {"XI0": (1, 1), "XI1": (15, 18), "XII": (9, 11)}
EXPECTED_LABELED_CUTS = {"XI0": 221490, "XI1": 3231320, "XII": 2474910}
COUNT_FIELDS = (
    "margins",
    "sorted cuts",
    "rooted cuts",
    "completed",
    "refined",
    "local",
    "joint",
    "covered",
)
EXPECTED_COUNTS = {
    "XI0": (1, 581, 28, 6203, 28, 30, 28, 28),
    "XI1": (18, 10107, 779, 693877, 0, 0, 0, 0),
    "XII": (11, 119647, 454, 23395, 872, 1259, 563, 558),
}
EXPECTED_FINGERPRINTS = {
    "profile counts": "9ec21eea7d04a7cf6a45e42d580f7f3a9a496b55b99f9877cfb906facd62183f",
    "ordered labels": "4096d7105af115cc6dd7c1447f5538247319f9c1b620fc88373778ac86ed420c",
    "ordered XII representatives": "9771e4a567a0d990d3b36655697069f08b870a041fc94771cb1bcbb51212d7e0",
}
EXPECTED_XII_REPRESENTATIVES = 528


def profiles(rank):
    _, width, _, floor, budget = RANKS[rank]
    types = tuple(
        (b, c)
        for b in range(floor - 10 * (width - 1), 11)
        for c in range(7 - budget, 8)
        if 0 <= b - c <= SIZE - width and (b, c) != T
    )
    return tuple(
        chosen
        for chosen in combinations_with_replacement(types, width)
        if sum(b for b, _ in chosen) >= floor
        and sum(7 - c for _, c in chosen) <= budget
    )


def columns(rank, selected):
    _, width, _, floor, budget = RANKS[rank]
    grade = sum(b for b, _ in selected)
    extra = sum(7 - c for _, c in selected)
    crossings = sum(b - c for b, c in selected) - 4
    for sizes in combinations_with_replacement(
        range(3 + grade - floor), SIZE - width - 1
    ):
        if (
            sum(sizes) == crossings
            and sum(max(0, 2 - q) for q in sizes) + extra <= budget
            and sum(max(0, q - 2) for q in sizes) <= grade - floor
        ):
            yield sizes


def roles(chosen):
    return (
        *tuple((0, b, c) for b, c in chosen),
        (1, 10, 6),
        *((2, 0, 0),) * (SIZE - len(chosen) - 1),
    )


def cut_graph(width, masks):
    return (
        *tuple(
            sum(1 << (width + i) for i, column in enumerate(masks) if column & (1 << v))
            for v in range(width)
        ),
        *masks,
    )


def cuts(rank, selected, counts):
    width = len(selected)
    degrees = tuple(b - c for b, c in selected)
    keys = set()
    labels = roles(selected)
    for q in columns(rank, selected):
        counts["margins"] += 1
        for masks in column_masks(degrees, q):
            counts["sorted cuts"] += 1
            cut = cut_graph(width, masks)
            key = canonical(cut, labels=labels)
            if key not in keys:
                keys.add(key)
                counts["rooted cuts"] += 1
                yield cut


def caps_for(graph, selected):
    width = len(selected)
    degrees = tuple(row.bit_count() for row in graph)
    if max(degrees) > 10:
        return degrees, None
    caps = (
        *tuple(c for _, c in selected),
        6,
        *tuple(min(6 if h == 3 else 7, 10 - h) for h in degrees[width + 1 :]),
    )
    return degrees, caps


def direct_d_rows(graph, degrees, caps, source):
    """Enumerate exactly the projected D ranks at the optimistic spoke caps."""
    old = graph[source]
    assert old.bit_count() == 4 and caps[source] == 6
    barred = old | (1 << source)
    for v in vertices(old):
        barred |= graph[v]
    candidates = tuple(vertices(W & ~barred))
    grades = tuple(h + c for h, c in zip(degrees, caps, strict=True))
    old_grade = sum(grades[v] for v in vertices(old))
    old_extra = sum(7 - caps[v] for v in vertices(old))
    for order, width, z, floor, budget in RANKS.values():
        if old_grade + 10 * (width - 4) < floor or old_extra > budget:
            continue
        for new in combinations(candidates, width - 4):
            new_mask = sum(1 << v for v in new)
            if any(graph[v] & new_mask for v in new):
                continue
            grade = old_grade + sum(grades[v] for v in new)
            extra = old_extra + sum(7 - caps[v] for v in new)
            if grade < floor or extra > budget:
                continue
            chosen = old | new_mask
            crossings = tuple(
                (graph[v] & chosen).bit_count()
                for v in vertices(W & ~(chosen | (1 << source)))
            )
            if (
                extra + sum(max(0, 2 - q) for q in crossings) <= budget
                and sum(max(0, q - 2) for q in crossings) <= grade - floor
            ):
                yield order, chosen, z


def clip(graph, degrees, caps, root, counts):
    while True:
        possible_ds = tuple(
            v
            for v, (h, c) in enumerate(zip(degrees, caps, strict=True))
            if (h, c) == (4, 6)
        )
        missing = tuple(
            v
            for v in possible_ds
            if next(direct_d_rows(graph, degrees, caps, v), None) is None
        )
        if not missing:
            return caps
        if any(v <= root for v in missing):
            counts["failed pinned D"] += 1
            return None
        counts["optional D deletions"] += len(missing)
        caps = tuple(5 if v in missing else c for v, c in enumerate(caps))


class Projection(HighProjection):
    def __init__(self, graph, caps, root, rank, explicit=False):
        self.root = root
        self.explicit = explicit
        self.order_required, _, self.mark_required, _, _ = RANKS[rank]
        self.nonmark_support = (1 << root) - 1
        adj, lows = ((*graph, 0), (*caps, 8)) if explicit else (graph, caps)
        super().__init__(adj, 12, isolate_count=int(not explicit), upper_lows=lows)

    def keeps(self, source, order, support, z=0):
        if source != self.root:
            return True
        marks = int(bool(support & J)) if self.explicit else z
        return (order, support & W, marks) == (
            self.order_required,
            self.nonmark_support,
            self.mark_required,
        )

    @cache
    def patterns(self, source, c):
        return tuple(
            row
            for row in super().patterns(source, c)
            if self.keeps(source, row.n, row.support, row.z)
        )


def initial_domains(degrees, caps, root):
    return tuple(
        (c,) if v <= root else tuple(range(max(0, 6 - h), c + 1))
        for v, (h, c) in enumerate(zip(degrees, caps, strict=True))
    )


def clear():
    Projection.patterns.cache_clear()
    HighProjection.patterns.cache_clear()


def audit_gate(graph, degrees, caps, counts):
    shape = HighProjection(graph, 12, isolate_count=1, upper_lows=caps)
    try:
        sums = shape.sums(caps)
        for v, (h, c) in enumerate(zip(degrees, caps, strict=True)):
            if (h, c) != (4, 6):
                continue
            expected = {
                (row.n, row.support, row.z)
                for row in shape.available(shape.patterns(v, c), sums)
            }
            actual = set(direct_d_rows(graph, degrees, caps, v))
            if actual != expected:
                raise ValueError(
                    ("D gate disagreement", graph, caps, v, actual, expected)
                )
            counts["D menus audited"] += 1
    finally:
        clear()


def exact(graph, degrees, caps, root, rank, counts, emit):
    shape = Projection(graph, caps, root, rank)
    ranges = initial_domains(degrees, caps, root)
    try:
        sums = shape.sums(caps)
        if not shape.possible(shape.global_options, sums):
            return
        counts["upper maximum"] += 1
        if not shape.possible(shape.isolated_options, sums):
            return
        counts["upper isolate"] += 1
        if any(
            not shape.possible(shape.patterns(v, caps[v]), sums)
            for v in range(root + 1)
        ):
            return
        counts["upper pinned"] += 1
        domains = tight_domains(shape, ranges, (), ())
        if not domains:
            return
        counts["refined"] += 1
        explicit = Projection(graph, caps, root, rank, explicit=True)
        expanded = tight_domains(explicit, ranges, (8,), (SIZE,))
        if domains != expanded:
            raise ValueError(
                ("compressed refinement disagreement", graph, caps, domains, expanded)
            )
        seen = set(supported_labels(explicit, degrees, expanded, (SIZE,)))
        compressed = set(supported_labels(shape, degrees, domains, ()))
        if compressed != seen:
            raise ValueError(
                ("compressed exact labels disagree", graph, caps, compressed ^ seen)
            )
        counts["refined expanded audits"] += 1
        for label in sorted(seen):
            counts["local"] += 1
            record = graph, (0,) * SIZE, 0, 1, label

            def row_filter(v, row):
                return explicit.keeps(v, row.order, row.support)

            args = dict(independence=12, row_filter=row_filter, low_good_types=(D, R))
            joint, _, stats = overlap_search(record, **args)
            counts["joint"] += joint
            covered, pairs, coverage = (False, 0, {})
            if joint:
                covered, pairs, coverage = overlap_search(record, coverage=True, **args)
                counts["covered"] += covered
            emit(
                {
                    "graph": graph,
                    "label": label,
                    "joint": joint,
                    "stats": stats,
                    "covered": covered,
                    "pairs": pairs,
                    "coverage stats": coverage,
                }
            )
    finally:
        clear()


def audit_coverage():
    counts = {}
    for rank, expected in EXPECTED_PROFILES.items():
        rank_counts = Counter()
        chosen = profiles(rank)
        assert (
            len(chosen),
            sum(len(tuple(columns(rank, p))) for p in chosen),
        ) == expected
        if rank == "XI0":
            assert chosen == (tuple(sorted((D, D, R, R, R, R))),)
        for selected in chosen:
            width = len(selected)
            degree = tuple(b - c for b, c in selected)
            for q in columns(rank, selected):
                # Compare after sorting equal margins, retaining every
                # selected vertex's label in both independent generators.
                expected_columns = set()
                for cut in bipartite_cuts(degree, (4, *q)):
                    normalized = tuple(
                        sorted(cut[width + 1 :], key=lambda m: (m.bit_count(), m))
                    )
                    expected_columns.add((cut[width], *normalized))
                    rank_counts["labeled cuts audited"] += 1
                actual_columns = set(column_masks(degree, q))
                if actual_columns != expected_columns:
                    raise ValueError(
                        (
                            "cut normalization disagreement",
                            rank,
                            selected,
                            q,
                            len(actual_columns),
                            len(expected_columns),
                        )
                    )
                rank_counts["cut margins audited"] += 1
                rank_counts["sorted cuts audited"] += len(actual_columns)
        if rank_counts["labeled cuts audited"] != EXPECTED_LABELED_CUTS[rank]:
            raise ValueError(
                f"Independent labeled cut count disagrees for {rank}: {rank_counts}"
            )
        counts[rank] = rank_counts
        print(json.dumps({"audit rank": rank, "counts": rank_counts}), flush=True)
    return counts


def run(rank, index, selected, emit, interval):
    counts = Counter()
    keys = set()
    root = len(selected)
    labels = roles(selected)
    root_order, _, mark, _, _ = RANKS[rank]
    for cut in cuts(rank, selected, counts):
        for graph in finish_cuts(cut, selected=root + 1):
            counts["completed"] += 1
            degrees, caps = caps_for(graph, selected)
            if caps is None:
                continue
            if counts["completed"] % 1021 == 1:
                audit_gate(graph, degrees, caps, counts)
            if (root_order, (1 << root) - 1, mark) not in direct_d_rows(
                graph, degrees, caps, root
            ):
                raise ValueError(
                    ("root misses its prescribed rank", rank, selected, graph)
                )
            caps = clip(graph, degrees, caps, root, counts)
            if caps is None:
                continue
            counts["D gate labeled"] += 1
            key = canonical(graph, labels=labels)
            if key in keys:
                continue
            keys.add(key)
            counts["D gate rooted"] += 1
            exact(graph, degrees, caps, root, rank, counts, emit)
        if counts["rooted cuts"] % interval == 0:
            emit({"kind": "checkpoint", "counts": counts})
    emit(
        {
            "kind": "profile complete",
            "rank": rank,
            "profile": index,
            "selected": selected,
            "counts": counts,
        }
    )
    return counts


def fingerprint(items):
    encoded = json.dumps(items, separators=(",", ":"), sort_keys=True).encode("ascii")
    return sha256(encoded).hexdigest()


def verify_receipt(path):
    """Check the full census receipt and return its report and XII representatives."""
    with path.open(encoding="utf-8-sig") as receipt:
        records = tuple(json.loads(line) for line in receipt)
    if (
        not records
        or records[0].get("kind") != "header"
        or records[-1].get("kind") != "complete"
    ):
        raise ValueError("Expected a completed rooted census receipt")
    if (
        records[0]["ranks"] != list(RANKS)
        or records[0]["selected profiles"] is not None
    ):
        raise ValueError("Receipt must contain the full unfiltered census")

    completed = [
        (row["rank"], row["profile"], row["selected"], row["counts"])
        for row in records
        if row.get("kind") == "profile complete"
    ]
    if [(rank, index) for rank, index, _, _ in completed] != [
        (rank, index)
        for rank, (count, _) in EXPECTED_PROFILES.items()
        for index in range(count)
    ]:
        raise ValueError("Receipt has wrong completed profile keys or order")

    labels = [
        (
            row["rank"],
            row["profile"],
            row["graph"],
            row["label"],
            row["joint"],
            row["covered"],
        )
        for row in records
        if "graph" in row
    ]
    totals = {rank: Counter() for rank in RANKS}
    for rank, _, _, counts in completed:
        totals[rank].update(counts)
    if totals != records[-1]["counts"]:
        raise ValueError("Receipt totals disagree with its completed profiles")
    for rank, total in totals.items():
        observed = tuple(total[field] for field in COUNT_FIELDS)
        if observed != EXPECTED_COUNTS[rank]:
            raise ValueError(f"Unexpected {rank} stage counts: {observed}")

    representatives = {}
    for rank, _, graph, label, _, covered in labels:
        if rank == "XII" and covered:
            colors = [(c, v == 7, v < 7) for v, c in enumerate(label)]
            key = canonical(tuple(graph), labels=colors)
            representatives.setdefault(key, (tuple(graph), tuple(label)))
    representatives = tuple(representatives.values())
    if len(representatives) != EXPECTED_XII_REPRESENTATIVES:
        raise ValueError("Unexpected number of rooted typed XII representatives")
    fingerprints = {
        "profile counts": fingerprint(completed),
        "ordered labels": fingerprint(labels),
        "ordered XII representatives": fingerprint(representatives),
    }
    if fingerprints != EXPECTED_FINGERPRINTS:
        raise ValueError(f"Unexpected census fingerprints: {fingerprints}")
    report = {
        "counts": totals,
        "XII representatives": len(representatives),
        "fingerprints": fingerprints,
    }
    return report, representatives


def covered_xii_labels(receipt):
    """Return ordered (graph, label) pairs from the verified XII handoff."""
    return verify_receipt(receipt)[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", choices=tuple(RANKS))
    parser.add_argument("--profile", type=int, action="append")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--interval", type=int, default=50)
    receipt = parser.add_mutually_exclusive_group()
    receipt.add_argument("--output", type=Path)
    receipt.add_argument("--verify-receipt", type=Path)
    args = parser.parse_args()
    if args.verify_receipt is not None:
        if args.rank or args.profile or args.audit:
            parser.error(
                "Verify the complete receipt without rank selectors or the cut audit"
            )
        report, _ = verify_receipt(args.verify_receipt)
        print(json.dumps({"verified": report}), flush=True)
        return
    if not args.audit and args.output is None:
        parser.error("Supply --audit, --output, or --verify-receipt")
    if args.profile and not args.rank:
        parser.error("Specify one rank when selecting profiles")
    if args.profile and any(
        not 0 <= index < EXPECTED_PROFILES[args.rank][0] for index in args.profile
    ):
        parser.error("A profile index is out of range for the selected rank")
    if args.interval < 1:
        parser.error("The checkpoint interval must be positive")
    if args.audit:
        print(json.dumps({"audit": audit_coverage()}), flush=True)
    if args.output is None:
        return
    with args.output.open("x", encoding="utf-8") as out:
        print(
            json.dumps(
                {
                    "kind": "header",
                    "generator sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                    "ranks": [args.rank] if args.rank else list(RANKS),
                    "selected profiles": args.profile,
                }
            ),
            file=out,
            flush=True,
        )
        totals = {}
        for rank in (args.rank,) if args.rank else RANKS:
            total = Counter()
            entries = profiles(rank)
            for index in args.profile if args.profile else range(len(entries)):

                def emit(record):
                    row = {"rank": rank, "profile": index, **record}
                    print(json.dumps(row), file=out, flush=True)
                    if "kind" in record or record["joint"]:
                        print(json.dumps(row), flush=True)

                total.update(run(rank, index, entries[index], emit, args.interval))
            totals[rank] = total
        report = {"kind": "complete", "counts": totals}
        print(json.dumps(report), file=out, flush=True)
        print(json.dumps(report), flush=True)
    if args.rank is None:
        report, _ = verify_receipt(args.output)
        print(json.dumps({"verified": report}), flush=True)


if __name__ == "__main__":
    main()
