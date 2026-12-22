"""Replay actual-low incidence at a zero-mark six-spoke grade-ten center."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path

from Order67FourteenHighMaxTenOneIsolateDIncidence import (
    KNOWN_LOW_GOOD,
    MinimalPresence,
    load_manifest,
    verify_archive,
    witness_prune,
)
from Order67FourteenHighMaxTenTenEightSpokes import terminal_choices
from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import (
    Paired,
    low_pairings,
    pair_domains,
)
from Order67FourteenHighMaxTenThreeIsolatesTwelveIncidence import FullIncidence
from Order67FourteenHighMaxTenZeroMarkDRoots import EXPECTED, D, R, verified_labels
from Order67TerminalScreen import FLOOR, vertices

MASK_COUNTS = {
    11: {"empty-pool": 1},
    12: {"paired-exit": 7, "empty-pool": 244, "empty-row": 597, "open": 55},
}
MASK_SHA256 = {
    11: "b5a096a7d7132b2487d0653b426aab2f819b24654698f7bb9b23620823fdd244",
    12: "fece0aff42bd5a1b9bc967cda40af2bee932096cb67d4c971fb02c672a41e637",
}


class ZeroMarkPresence(MinimalPresence):
    def __init__(self, graph, label, domains, good, pure, d_centers):
        FullIncidence.__init__(
            self, graph, label, domains, good, pure, pure, None, isolate_count=0
        )
        self.requests = []
        self.d_centers = d_centers

    def copy_bound(self, mark, row, contacts, bound):
        if (
            mark in self.d_centers
            and row.support.bit_count() == 8
            and row.complete
            and self.retains_all_unhit(row)
            and contacts & (1 << mark)
            and not contacts & row.support
            and contacts != 1 << mark
        ):
            # The zero-mark D-XII cap makes every retained old low exclusive.
            return 0
        return super().copy_bound(mark, row, contacts, bound)

    def compulsory_pairs(self):
        required = set()
        for a in vertices(self.pure):
            for b in vertices(self.good & ~(1 << a) & ~self.adj[a]):
                if self.adj[a] & self.adj[b]:
                    continue
                if all(
                    self.pure & ((1 << z) | (1 << b)) or self.adj[z] & self.adj[b]
                    for z in vertices(self.adj[a])
                ):
                    required.add(tuple(sorted((a, b))))
        return tuple(sorted(required))


def projection_for(graph, label, *, order=12):
    root = 8 if order == 12 else 6
    root_support = (1 << root) - 1
    kinds = tuple((adj.bit_count() + c, c) for adj, c in zip(graph, label, strict=True))
    pure = sum(1 << v for v, kind in enumerate(kinds) if kind in (D, R))
    record = graph, (0,) * len(graph), 0, 0, label
    choices = terminal_choices(record, independence=12, low_good_types=KNOWN_LOW_GOOD)
    good = choices.low_good | pure
    costs = tuple(14 - b if pure & (1 << v) else 0 for v, (b, _) in enumerate(kinds))
    domains = {v: set() for v in choices.marks}
    for source, row in choices.options:
        support, row_order, allowance, _, _ = row
        if source == root and (row_order != order or support != root_support):
            continue
        width = support.bit_count()
        raw = 5 * (row_order - width) + sum(kinds[v][0] for v in vertices(support))
        known = raw - FLOOR[row_order] - allowance
        allowance = min(
            allowance,
            17 * row_order - 134 - known - sum(costs[v] for v in vertices(support)),
        )
        if allowance < 0:
            continue
        old = graph[source] if source >= 0 else 0
        lost = old & ~support
        moves = row_order - kinds[source][0] if source >= 0 else 0
        complete = (
            source >= 0 and width == old.bit_count() + 2 * moves - lost.bit_count()
        )
        if complete:
            for pairs in low_pairings(graph, pure, lost, support & ~old):
                domains[source].add(
                    Paired(support, allowance, True, tuple(sorted(pairs)))
                )
        else:
            domains[source].add(Paired(support, allowance, False, ()))
    live = pair_domains({v: tuple(sorted(rows)) for v, rows in domains.items()}, good)
    centers = frozenset(v for v, kind in enumerate(kinds) if kind == D)
    return ZeroMarkPresence(graph, label, live, good, pure, centers) if live else None


def mask_digest(records):
    rows = (json.loads(json.dumps(row)) for row in records)
    suffix = "\n".join(
        json.dumps(row, separators=(",", ":"), sort_keys=True) for row in rows
    )
    return sha256((suffix + "\n").encode("ascii")).hexdigest()


def replay(path, order, *, archive=None, manifest=None, selected=None):
    _, labels = verified_labels(path, order)
    counts = Counter()
    outcomes = []
    archives = set()
    for index, (graph, label) in enumerate(labels):
        if selected is not None and index not in selected:
            continue
        projection = projection_for(graph, label, order=order)
        row = (
            witness_prune(projection)
            if projection is not None
            else dict(result="paired-exit")
        )
        result = dict(index=index, graph=graph, label=label, **row)
        outcomes.append(result)
        counts[row["result"]] += 1
        if row["result"] == "open" and archive is not None:
            case_id = f"case-{index:04}"
            result = dict(
                result,
                dimacs_sha256=verify_archive(
                    archive, case_id, projection.build_blueprint(), manifest
                ),
            )
            archives.add(case_id)
        print(json.dumps(result), flush=True)
    if selected is None:
        if counts != MASK_COUNTS[order] or mask_digest(outcomes) != MASK_SHA256[order]:
            raise ValueError(f"Unexpected order-{order} mask outcomes: {counts}")
        if manifest is not None and set(manifest) != archives:
            raise ValueError("Manifest differs from the complete set of open cases")
    print(json.dumps(dict(counts=counts, archives_verified=len(archives))), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=(11, 12))
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--case-index", type=int, action="append")
    args = parser.parse_args()
    if args.case_index and any(
        not 0 <= i < EXPECTED[args.order]["representatives"] for i in args.case_index
    ):
        parser.error("Case index must name a representative in the selected rank")
    manifest = load_manifest(args.manifest) if args.manifest else None
    archive = args.archive or (args.manifest.parent if args.manifest else None)
    replay(
        args.receipt,
        args.order,
        archive=archive,
        manifest=manifest,
        selected=set(args.case_index) if args.case_index else None,
    )


if __name__ == "__main__":
    main()
