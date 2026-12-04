"""Replay necessary low-mask witnesses for the sole-isolate degree-five labels."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from Order67FourteenHighMaxTenOneIsolateDIncidence import (
    KNOWN_LOW_GOOD,
    MARK,
    MARK_BIT,
    MinimalPresence,
    R,
    witness_prune,
)
from Order67FourteenHighMaxTenTenEightSpokes import terminal_choices
from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import (
    Paired,
    low_pairings,
    pair_domains,
)
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import receipt_records
from Order67FourteenHighSixXSevenUsedGradeTen import canonical
from Order67TerminalScreen import FLOOR, vertices

P = (10, 5)
V = (8, 7)
JOINT_LABEL_SHA256 = "baed34862ef7bdaaf070971d143b18ebcd3057d14e3166933858145e0cbebe86"
EXACT_LABEL_SHA256 = "1b6d9ee9d563ec00ffb2014a3dd85ad3a03bd50c319edacbffd8a6d1e68692a8"
EXPECTED = {
    113: (JOINT_LABEL_SHA256, {"empty-pool": 62, "empty-row": 28, "paired-exit": 1}),
    1172: (EXACT_LABEL_SHA256, {"empty-pool": 73, "empty-row": 28, "paired-exit": 421}),
}


class DegreeFiveIncidence(MinimalPresence):
    def compulsory_pairs(self):
        kinds = tuple(
            (row.bit_count() + c, c) for row, c in zip(self.adj, self.lows, strict=True)
        )
        required = {(v, MARK) for v in vertices(self.good & ~MARK_BIT)}
        required.update((v, MARK) for v, kind in enumerate(kinds) if kind == V)
        for a, kind in enumerate(kinds):
            if kind != R:
                continue
            for b in vertices(self.good & ~MARK_BIT & ~(1 << a) & ~self.adj[a]):
                if self.adj[a] & self.adj[b]:
                    continue
                if all(
                    self.pure & ((1 << z) | (1 << b)) or self.adj[z] & self.adj[b]
                    for z in vertices(self.adj[a])
                ):
                    required.add(tuple(sorted((a, b))))
        for a, b in combinations((v for v, kind in enumerate(kinds) if kind == P), 2):
            if not (self.adj[a] & (1 << b) or self.adj[a] & self.adj[b]):
                required.add((a, b))
        return tuple(sorted(required))


def projection_for(graph, label):
    degrees = tuple(row.bit_count() for row in graph)
    if len(graph) != MARK or len(label) != MARK or max(degrees) != 5:
        raise ValueError(
            "Expected thirteen nonmarks with maximum bare high degree five"
        )
    kinds = tuple((h + c, c) for h, c in zip(degrees, label, strict=True))
    if not all(6 <= b <= 10 and 0 <= c < 8 for b, c in kinds):
        raise ValueError("Spoke label does not describe the high set")
    if (10, 6) in kinds or (10, 7) in kinds or P not in kinds:
        raise ValueError("Expected a grade ten and no six- or seven-spoke grade ten")
    adj, kinds = (*graph, 0), (*kinds, (8, 8))
    pure = MARK_BIT | sum(1 << v for v, kind in enumerate(kinds) if kind in (P, R))
    record = graph, (0,) * len(graph), 0, 1, label
    choices = terminal_choices(record, independence=12, low_good_types=KNOWN_LOW_GOOD)
    good = pure | sum(1 << v for v, kind in enumerate(kinds) if kind in KNOWN_LOW_GOOD)
    costs = tuple(14 - b if pure & (1 << v) else 0 for v, (b, _) in enumerate(kinds))
    domains = {source: set() for source in choices.marks}
    for source, row in choices.options:
        support, order, bare_allowance, _, _ = row
        width = support.bit_count()
        raw = 5 * (order - width) + sum(kinds[v][0] for v in vertices(support))
        known_excess = raw - FLOOR[order] - bare_allowance
        ordinary_allowance = (
            17 * order - 134 - known_excess - sum(costs[v] for v in vertices(support))
        )
        allowance = min(bare_allowance, ordinary_allowance)
        if allowance < 0:
            continue
        old = adj[source] if source >= 0 else 0
        lost = old & ~support
        moves = order - kinds[source][0] if source >= 0 else 0
        complete = (
            source >= 0 and width == old.bit_count() + 2 * moves - lost.bit_count()
        )
        if complete:
            for pairs in low_pairings(adj, pure, lost, support & ~old):
                domains[source].add(
                    Paired(support, allowance, True, tuple(sorted(pairs)))
                )
        else:
            domains[source].add(Paired(support, allowance, False, ()))
    paired = pair_domains({v: tuple(sorted(rows)) for v, rows in domains.items()}, good)
    return DegreeFiveIncidence(graph, label, paired, good, pure) if paired else None


def labels_from(receipt, *, joint_only=True):
    labels = [
        (tuple(row["graph"]), tuple(row["label"]))
        for row in receipt_records(receipt)
        if "label" in row and (not joint_only or row.get("joint") is True)
    ]
    encoded = "".join(
        json.dumps(label, separators=(",", ":")) + "\n" for label in sorted(labels)
    )
    expected = EXPECTED.get(len(labels))
    if expected is None or sha256(encoded.encode("ascii")).hexdigest() != expected[0]:
        raise ValueError("Receipt does not contain the complete rooted survivor census")
    return labels


def outcomes(labels):
    seen = set()
    for graph, label in labels:
        key = canonical(graph, labels=label)
        if key in seen:
            continue
        seen.add(key)
        projection = projection_for(graph, label)
        result = witness_prune(projection) if projection else dict(result="paired-exit")
        yield dict(graph=graph, label=label, **result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    counts = Counter()
    labels = labels_from(args.receipt, joint_only=False)
    digest, expected = EXPECTED[len(labels)]
    degree_five = [
        (graph, label)
        for graph, label in labels
        if max(row.bit_count() for row in graph) == 5
    ]
    for record in outcomes(degree_five):
        counts[record["result"]] += 1
        print(json.dumps(record), flush=True)
    if counts != Counter(expected):
        raise ValueError(f"Unexpected actual-low census: {counts}")
    print(
        json.dumps(dict(counts=counts, rooted=len(labels), sha256=digest)),
        flush=True,
    )


if __name__ == "__main__":
    main()
