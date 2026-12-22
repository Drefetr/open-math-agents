"""Rooted cut census at a grade (10,6) high when no eight-spoke highs exist."""

import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from Order67FourteenHighMaxTenElevenEightSpokes import tight_domains
from Order67FourteenHighMaxTenFiveSpokesPairDouble import finish_cuts
from Order67FourteenHighMaxTenOneIsolateDRoots import fingerprint
from Order67FourteenHighMaxTenSevenSpokesAttached import supported_labels
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import overlap_search
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import column_masks
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import vertices

SIZE = 14
W = (1 << SIZE) - 1
D, R = (10, 6), (9, 7)
RANKS = {11: (6, 56, 4), 12: (8, 70, 0)}
EXPECTED = {
    11: {
        "profiles": 19,
        "representatives": 1,
        "profile sha256": "7f4634fbc474905b3943680aec766cb2a680b46b7565d37fd24647ce8d3cb0a0",
        "label sha256": "4351fd98a05426fa928987a0b1a0d1347df66e5e619bee4b08e861880d37ae30",
        "representative sha256": "37389e2862fbedd2ab14da1dafcce927168a1eca92d0c5130ca79ac4f02a3bed",
    },
    12: {
        "profiles": 4,
        "representatives": 903,
        "profile sha256": "23358286e7640788de3c13aecd71882a15790343a0a63d0beffde3a475c62ced",
        "label sha256": "5cf9b9c4afbb3f8224e3754073e134a92379f03cc2e23a531a8ae07d9ccf658e",
        "representative sha256": "8e81b8e11c413c95955613aab8f10b9400a09680471bbef41fabe3d5d09268e5",
    },
}


def profiles(order):
    width, grade, slack = RANKS[order]
    kinds = tuple(
        (b, c)
        for b in range(max(6, grade - 10 * (width - 1)), 11)
        for c in range(7 - slack, 8)
        if 0 <= b - c <= SIZE - width and (b, c) != (10, 7)
    )
    for selected in combinations_with_replacement(kinds, width):
        if (
            sum(b for b, _ in selected) >= grade
            and sum(7 - c for _, c in selected) <= slack
        ):
            yield selected


def cut_margins(order, selected):
    width, grade, budget = RANKS[order]
    spare = sum(b for b, _ in selected) - grade
    extra = sum(7 - c for _, c in selected)
    other = sum(b - c for b, c in selected) - 4
    for margins in combinations_with_replacement(
        range(min(width, 2 + spare) + 1), SIZE - width - 1
    ):
        if (
            sum(margins) == other
            and extra + sum(max(0, 2 - n) for n in margins) <= budget
            and sum(max(0, n - 2) for n in margins) <= spare
        ):
            yield margins


def cut_graph(width, columns):
    rows = tuple(
        sum(1 << (width + u) for u, col in enumerate(columns) if col & (1 << v))
        for v in range(width)
    )
    return rows + columns


def degree_two_columns(degrees, margins):
    """Generate one cut per ordering of the selected degree-two rows."""
    if tuple(sorted(degrees)) != degrees or max(degrees) > 2:
        raise ValueError("Expected the XII degrees in nondecreasing order")
    outstanding = (4, *margins)

    def edge_lists(remaining, start=0):
        while start < len(remaining) and not remaining[start]:
            start += 1
        if start == len(remaining):
            yield ()
            return
        choices = tuple(i for i in range(start + 1, len(remaining)) if remaining[i])
        for ends in combinations_with_replacement(choices, remaining[start]):
            next_remaining = list(remaining)
            next_remaining[start] = 0
            for end in ends:
                next_remaining[end] -= 1
            if any(count < 0 for count in next_remaining):
                continue
            prefix = tuple((start, end) for end in ends)
            for rest in edge_lists(tuple(next_remaining), start + 1):
                yield prefix + rest

    for leaves in combinations_with_replacement(
        range(len(outstanding)), degrees.count(1)
    ):
        residual = tuple(n - leaves.count(i) for i, n in enumerate(outstanding))
        if any(n < 0 for n in residual):
            continue
        for edges in edge_lists(residual):
            rows = ((),) * degrees.count(0) + tuple((v,) for v in leaves) + edges
            if len(rows) != len(degrees):
                raise ValueError("Residual column totals disagree with the row degrees")
            yield tuple(
                sum(1 << i for i, ending in enumerate(rows) if v in ending)
                for v in range(len(outstanding))
            )


def d_options(graph, degree, caps, root):
    old = graph[root]
    barred = old | (1 << root)
    for v in vertices(old):
        barred |= graph[v]
    candidates = tuple(vertices(W & ~barred))
    old_grade = sum(degree[v] + caps[v] for v in vertices(old))
    old_extra = sum(7 - caps[v] for v in vertices(old))
    for order, (width, floor, budget) in RANKS.items():
        if old_grade + 10 * (width - 4) < floor or old_extra > budget:
            continue
        for entrants in combinations(candidates, width - 4):
            new = sum(1 << v for v in entrants)
            if any(graph[v] & new for v in entrants):
                continue
            grade = old_grade + sum(degree[v] + caps[v] for v in entrants)
            extra = old_extra + sum(7 - caps[v] for v in entrants)
            if grade < floor or extra > budget:
                continue
            support = old | new
            crossing = tuple(
                (graph[v] & support).bit_count()
                for v in vertices(W & ~(support | (1 << root)))
            )
            if (
                extra + sum(max(0, 2 - n) for n in crossing) <= budget
                and sum(max(0, n - 2) for n in crossing) <= grade - floor
            ):
                yield order, support


def clip(graph, degree, caps, root):
    while True:
        failed = tuple(
            v
            for v in range(SIZE)
            if (degree[v], caps[v]) == (4, 6)
            and next(d_options(graph, degree, caps, v), None) is None
        )
        if not failed:
            return caps
        if any(v <= root for v in failed):
            return None
        caps = tuple(5 if v in failed else c for v, c in enumerate(caps))


def audit_d_gate(graph, degree, caps, counts):
    shape = HighProjection(graph, 12, isolate_count=0, upper_lows=caps)
    try:
        sums = shape.sums(caps)
        for source, kind in enumerate(zip(degree, caps, strict=True)):
            if kind != (4, 6):
                continue
            expected = {
                (row.n, row.support)
                for row in shape.available(shape.patterns(source, 6), sums)
            }
            actual = set(d_options(graph, degree, caps, source))
            if expected != actual:
                raise ValueError(
                    ("D gate disagreement", graph, source, expected, actual)
                )
            counts["D gates audited"] += 1
    finally:
        HighProjection.patterns.cache_clear()


class Projection(HighProjection):
    def __init__(self, graph, caps, root, order):
        self.root, self.order_required = root, order
        super().__init__(graph, 12, isolate_count=0, upper_lows=caps)

    def keeps(self, source, order, support):
        return source != self.root or (order, support) == (
            self.order_required,
            (1 << self.root) - 1,
        )

    @cache
    def patterns(self, source, c):
        return tuple(
            row
            for row in super().patterns(source, c)
            if self.keeps(source, row.n, row.support)
        )


def projected_labels(order, graph, degree, caps, root, counts):
    shape = Projection(graph, caps, root, order)
    try:
        sums = shape.sums(caps)
        if not shape.possible(shape.global_options, sums):
            return
        counts["maximum"] += 1
        if any(
            not shape.possible(shape.patterns(v, caps[v]), sums)
            for v in range(root + 1)
        ):
            return
        counts["pinned"] += 1
        ranges = tuple(
            (c,) if v <= root else tuple(range(max(0, 6 - h), c + 1))
            for v, (h, c) in enumerate(zip(degree, caps, strict=True))
        )
        domains = tight_domains(shape, ranges, (), ())
        if not domains:
            return
        counts["refined"] += 1
        for label in supported_labels(shape, degree, domains, ()):
            counts["local"] += 1
            args = dict(
                independence=12,
                low_good_types=(D, R),
                row_filter=lambda v, row: shape.keeps(v, row.order, row.support),
            )
            record = graph, (0,) * SIZE, 0, 0, label
            joint, _, stats = overlap_search(record, **args)
            counts["joint"] += joint
            covered = (
                overlap_search(record, coverage=True, **args)[0] if joint else False
            )
            counts["covered"] += covered
            yield dict(
                graph=graph, label=label, joint=joint, covered=covered, stats=stats
            )
    finally:
        Projection.patterns.cache_clear()
        HighProjection.patterns.cache_clear()


def run(order, selected, emit, cut_generator=column_masks):
    root = len(selected)
    colors = ((0, b, c) for b, c in selected)
    colors = (*colors, (1, *D), *((2, 0, 0),) * (SIZE - root - 1))
    degrees = tuple(b - c for b, c in selected)
    fixed = tuple(c for _, c in selected) + (6,)
    cut_keys, graph_keys, counts = set(), set(), Counter()
    for margins in cut_margins(order, selected):
        counts["margins"] += 1
        for columns in cut_generator(degrees, margins):
            counts["cuts before canonicalization"] += 1
            cut = cut_graph(root, columns)
            key = canonical(cut, labels=colors)
            if key in cut_keys:
                continue
            cut_keys.add(key)
            counts["rooted cuts"] += 1
            for graph in finish_cuts(cut, selected=root + 1):
                counts["completed"] += 1
                degree = tuple(row.bit_count() for row in graph)
                if max(degree) > 10:
                    continue
                caps = fixed + tuple(
                    min(6 if h == 3 else 7, 10 - h) for h in degree[root + 1 :]
                )
                if counts["completed"] % 1021 == 1:
                    audit_d_gate(graph, degree, caps, counts)
                caps = clip(graph, degree, caps, root)
                if caps is None:
                    continue
                counts["D gate"] += 1
                key = canonical(graph, labels=colors)
                if key in graph_keys:
                    continue
                graph_keys.add(key)
                counts["rooted D gate"] += 1
                for result in projected_labels(
                    order, graph, degree, caps, root, counts
                ):
                    emit(result)
    return counts


def verified_labels(path, order):
    """Verify the full sorted-column receipt and return its typed representatives."""
    with path.open(encoding="utf-8-sig") as file:
        records = tuple(json.loads(line) for line in file)
    if any(row["order"] != order for row in records):
        raise ValueError(f"Expected a completed receipt for order {order}")
    expected = EXPECTED[order]
    root = RANKS[order][0]
    completed, labels = [], []
    for row in records:
        if "counts" in row:
            counts = dict(row["counts"])
            counts.pop("D gates audited", None)
            if "cuts before canonicalization" in counts:
                counts["sorted cuts"] = counts.pop("cuts before canonicalization")
            completed.append((row["profile"], row["selected"], counts))
        else:
            labels.append(
                (
                    row["profile"],
                    row["graph"],
                    row["label"],
                    row["joint"],
                    row["covered"],
                )
            )
    if (
        [i for i, _, _ in completed] != list(range(expected["profiles"]))
        or fingerprint(completed) != expected["profile sha256"]
        or fingerprint(labels) != expected["label sha256"]
    ):
        raise ValueError(f"Order-{order} receipt has unexpected profiles or labels")
    representatives = {}
    for _, graph, label, _, covered in labels:
        if covered:
            graph, label = tuple(graph), tuple(label)
            key = canonical(
                graph, labels=[(c, v == root, v < root) for v, c in enumerate(label)]
            )
            representatives.setdefault(key, (graph, label))
    representatives = tuple(representatives.values())
    if (
        len(representatives) != expected["representatives"]
        or fingerprint(representatives) != expected["representative sha256"]
    ):
        raise ValueError(
            f"Order-{order} receipt has unexpected rooted typed representatives"
        )
    totals = Counter()
    for _, _, counts in completed:
        totals.update(counts)
    return totals, representatives


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=tuple(RANKS))
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--profile", type=int)
    parser.add_argument("--degree-two-cuts", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    if args.verify_only:
        if args.profile is not None or args.degree_two_cuts:
            parser.error(
                "Verify the full sorted-column receipt without additional selectors"
            )
        totals, labels = verified_labels(args.receipt, args.order)
        print(
            json.dumps(dict(verified=totals, representatives=len(labels))), flush=True
        )
        return
    if args.degree_two_cuts and args.order != 12:
        parser.error("The degree-two cut scheme applies at XII")
    selected_profiles = tuple(profiles(args.order))
    if args.profile is not None and not 0 <= args.profile < len(selected_profiles):
        parser.error("Profile index out of range")
    print(
        json.dumps(dict(order=args.order, profiles=len(selected_profiles))), flush=True
    )
    with args.receipt.open("x", encoding="utf-8") as out:
        total = Counter()
        for i, selected in enumerate(selected_profiles):
            if args.profile is not None and i != args.profile:
                continue

            def emit(record):
                print(
                    json.dumps(dict(order=args.order, profile=i, **record)),
                    file=out,
                    flush=True,
                )

            counts = run(
                args.order,
                selected,
                emit,
                degree_two_columns if args.degree_two_cuts else column_masks,
            )
            finish = dict(selected=selected, counts=counts)
            emit(finish)
            print(json.dumps(dict(profile=i, **finish)), flush=True)
            total.update(counts)
        print(json.dumps(dict(total=total)), flush=True)
    if args.profile is None and not args.degree_two_cuts:
        totals, labels = verified_labels(args.receipt, args.order)
        print(
            json.dumps(dict(verified=totals, representatives=len(labels))), flush=True
        )


if __name__ == "__main__":
    main()
