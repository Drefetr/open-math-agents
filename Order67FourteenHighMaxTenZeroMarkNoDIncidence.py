"""Replay actual-low conditions for zero-mark labels after excluding (10,6)."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from Order67FourteenHighMaxTenOneIsolateDIncidence import (
    encode_dimacs,
    load_manifest,
    verify_archive,
    witness_prune,
)
from Order67FourteenHighMaxTenSixIsolates import HighProjection
from Order67FourteenHighMaxTenTenEightSpokes import terminal_choices
from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import (
    Paired,
    low_pairings,
    pair_domains,
)
from Order67FourteenHighMaxTenTwoSpokesTwelveIsolatedD import receipt_records
from Order67FourteenHighMaxTenZeroMarkDIncidence import ZeroMarkPresence
from Order67FourteenHighMaxTenZeroMarkNoD import LOW_GOOD
from Order67TerminalScreen import FLOOR, vertices

P, R = (10, 5), (9, 7)
EXPECTED = {
    5: (
        779,
        "4c4a8dc281fb274af4784aad8965accf6490f139790e5898fd3d845b88ebc402",
        {"paired-exit": 7, "empty-pool": 407, "empty-row": 91, "open": 3},
    ),
    6: (
        140,
        "3c5ec8d91320044834adcb5d855a0bbf1e2e90545beffec9bc0eedeac3978779",
        {"paired-exit": 88, "empty-pool": 14, "empty-row": 5, "open": 5},
    ),
    7: (
        94,
        "7948125d7d01468c74aa2d866d2b260a6ba10d2a9462dbc407269b84c61459f6",
        {"paired-exit": 67, "empty-pool": 1},
    ),
    8: (
        6,
        "1453425b2a425587cdea37c0251137ba4ecd3a923c00638accd5076ec05b0803",
        {"paired-exit": 6},
    ),
}


def append_possible(shape, source, high):
    h = shape.degrees[source]
    c = shape.caps[source]
    for order in range(max(9, h + c + 1), shape.order + 1):
        moves = order - h - c - 1
        for (
            support,
            width,
            base,
            excess,
            shortage,
            crosses,
            spoke_sum,
        ) in shape.contexts:
            if support & 1 << source:
                continue
            kept = crosses[source]
            lost = h - kept
            if lost > moves or width > h + int(high) + 2 * moves - lost:
                continue
            r = max(0, c - moves + lost)
            if width + r > order:
                continue
            e = excess - max(0, kept - 2) + max(0, kept + r - 2)
            s = shortage - max(0, 2 - kept)
            if (
                FLOOR[order] + e <= 5 * order + base + spoke_sum
                and FLOOR[order] + r + s + 7 * width <= 5 * order + 28 + spoke_sum
            ):
                return True
    return False


class NoDIncidence(ZeroMarkPresence):
    def __init__(self, graph, label, domains, good, pure, high_good):
        super().__init__(graph, label, domains, good, pure, frozenset())
        self.high_good = high_good

    def compulsory_pairs(self):
        required = set()
        for a in vertices(self.high_good):
            for b in vertices(self.good & ~(1 << a) & ~self.adj[a]):
                if self.adj[a] & self.adj[b]:
                    continue
                if all(
                    self.pure & ((1 << z) | (1 << b)) or self.adj[z] & self.adj[b]
                    for z in vertices(self.adj[a])
                ):
                    required.add(tuple(sorted((a, b))))
        p_vertices = (
            v
            for v, (row, c) in enumerate(zip(self.adj, self.lows, strict=True))
            if (row.bit_count() + c, c) == P
        )
        for a, b in combinations(p_vertices, 2):
            if not (self.adj[a] & 1 << b or self.adj[a] & self.adj[b]):
                required.add((a, b))
        return tuple(sorted(required))


def projection_for(graph, label):
    kinds = tuple((row.bit_count() + c, c) for row, c in zip(graph, label, strict=True))
    if (
        len(graph) != 14
        or max(b for b, c in kinds) != 10
        or any(
            not (6 <= b <= 10 and 0 <= c <= 7) or (b == 10 and c > 5) for b, c in kinds
        )
    ):
        raise ValueError("Invalid grade or spoke count")
    shape = HighProjection(graph, 12, isolate_count=0, upper_lows=label)
    try:
        high_good = sum(
            1 << v
            for v, (b, _) in enumerate(kinds)
            if b >= 7 and not append_possible(shape, v, True)
        )
        low_good = sum(
            1 << v
            for v, (b, _) in enumerate(kinds)
            if b >= 7 and not append_possible(shape, v, False)
        )
    finally:
        HighProjection.patterns.cache_clear()
    pure = (high_good & low_good) | sum(
        1 << v for v, kind in enumerate(kinds) if kind in (P, R)
    )
    choices = terminal_choices(
        (graph, (0,) * len(graph), 0, 0, label),
        independence=12,
        low_good_types=LOW_GOOD,
    )
    good = choices.low_good | low_good | pure
    costs = tuple(14 - b if pure & (1 << v) else 0 for v, (b, _) in enumerate(kinds))
    domains = {source: set() for source in choices.marks}
    for source, row in choices.options:
        support, order, bare_allowance, _, _ = row
        width = support.bit_count()
        raw = 5 * (order - width) + sum(kinds[v][0] for v in vertices(support))
        known = raw - FLOOR[order] - bare_allowance
        allowance = min(
            bare_allowance,
            17 * order - 134 - known - sum(costs[v] for v in vertices(support)),
        )
        if allowance < 0:
            continue
        old = graph[source] if source >= 0 else 0
        lost = old & ~support
        moves = order - kinds[source][0] if source >= 0 else 0
        full = source >= 0 and width == old.bit_count() + 2 * moves - lost.bit_count()
        if full:
            for pairs in low_pairings(graph, pure, lost, support & ~old):
                domains[source].add(
                    Paired(support, allowance, True, tuple(sorted(pairs)))
                )
        else:
            domains[source].add(Paired(support, allowance, False, ()))
    paired = pair_domains({v: tuple(sorted(rows)) for v, rows in domains.items()}, good)
    facts = dict(
        pure=tuple(vertices(pure)),
        low_good=tuple(vertices(good)),
        high_good=tuple(vertices(high_good)),
    )
    if not paired:
        return None, facts
    return NoDIncidence(graph, label, paired, good, pure, high_good), facts


def case_id(graph, label):
    encoded = json.dumps((graph, label), separators=(",", ":")).encode("ascii")
    return f"case-{sha256(encoded).hexdigest()}"


def connected_key(graph, label):
    """Canonical typed adjacency via refinement and individualization."""
    initial = {}
    for v, (row, low) in enumerate(zip(graph, label, strict=True)):
        color = (low, row.bit_count())
        initial[color] = initial.get(color, 0) | (1 << v)

    def visit(cells):
        while True:
            refined = []
            for cell in cells:
                if cell & (cell - 1) == 0:
                    refined.append(cell)
                    continue
                groups = {}
                for v in vertices(cell):
                    signature = tuple((graph[v] & other).bit_count() for other in cells)
                    groups[signature] = groups.get(signature, 0) | (1 << v)
                refined.extend(groups[signature] for signature in sorted(groups))
            if len(refined) == len(cells):
                break
            cells = tuple(refined)

        target = min(
            ((cell.bit_count(), i) for i, cell in enumerate(cells) if cell & (cell - 1)),
            default=None,
        )
        if target is None:
            order = tuple(cell.bit_length() - 1 for cell in cells)
            columns = [0] * len(order)
            for i, v in enumerate(order):
                columns[v] = 1 << i
            return (
                tuple(sum(columns[w] for w in vertices(graph[v])) for v in order),
                tuple(label[v] for v in order),
            )

        _, i = target
        cell = cells[i]
        open_seen = set()
        closed_seen = set()
        best = None
        for v in vertices(cell):
            bit = 1 << v
            neighborhood = graph[v]
            closed = neighborhood | bit
            # Twins in this cell can be swapped while fixing every other vertex.
            if neighborhood in open_seen or closed in closed_seen:
                continue
            open_seen.add(neighborhood)
            closed_seen.add(closed)
            key = visit(cells[:i] + (bit, cell ^ bit) + cells[i + 1 :])
            if best is None or key < best:
                best = key
        return best

    return visit(tuple(initial[color] for color in sorted(initial)))


def component_key(graph, label):
    """Compare typed connected components instead of permuting across them."""
    remaining = set(range(len(graph)))
    keys = []
    while remaining:
        pending = [min(remaining)]
        component = []
        while pending:
            v = pending.pop()
            if v in remaining:
                remaining.remove(v)
                component.append(v)
                pending.extend(vertices(graph[v]))
        component.sort()
        columns = {v: 1 << i for i, v in enumerate(component)}
        local_graph = tuple(sum(columns[w] for w in vertices(graph[v])) for v in component)
        local_label = tuple(label[v] for v in component)
        keys.append(connected_key(local_graph, local_label))
    return tuple(sorted(keys))


def write_formula(directory, name, blueprint):
    encoded = json.dumps(blueprint, separators=(",", ":")) + "\n"
    (directory / f"{name}.json").write_bytes(encoded.encode("ascii"))
    dimacs = encode_dimacs(blueprint)
    (directory / f"{name}.cnf").write_bytes(dimacs)
    return sha256(dimacs).hexdigest()


def replay(receipts, peak, *, emit_formulas=None, manifest_path=None, require_complete=False):
    labels = [
        (tuple(row["graph"]), tuple(row["label"]))
        for receipt in receipts
        for row in receipt_records(receipt)
        if row.get("joint") is True
        and max(mask.bit_count() for mask in row["graph"]) == peak
    ]
    rooted = sorted(set(labels))
    encoded = "".join(
        json.dumps(label, separators=(",", ":")) + "\n" for label in rooted
    )
    digest = sha256(encoded.encode("ascii")).hexdigest()
    expected = EXPECTED.get(peak) if peak in (7, 8) or require_complete else None
    if require_complete and expected is None:
        raise ValueError(f"No complete degree-{peak} fingerprint is recorded")
    if expected is not None and (len(rooted), digest) != expected[:2]:
        raise ValueError(
            f"Degree-{peak} receipt does not contain the rooted survivor census"
        )
    counts = Counter()
    seen = set()
    generated = set()
    manifest = load_manifest(manifest_path) if manifest_path is not None else None
    if emit_formulas is not None:
        emit_formulas.mkdir(parents=True, exist_ok=True)
    for graph, label in rooted:
        key = component_key(graph, label)
        if key in seen:
            continue
        seen.add(key)
        projection, facts = projection_for(graph, label)
        outcome = (
            witness_prune(projection) if projection else dict(result="paired-exit")
        )
        if outcome["result"] == "open" and (emit_formulas is not None or manifest is not None):
            name = case_id(graph, label)
            blueprint = projection.build_blueprint()
            if manifest is not None:
                cnf_digest = verify_archive(manifest_path.parent, name, blueprint, manifest)
            else:
                cnf_digest = write_formula(emit_formulas, name, blueprint)
            generated.add(name)
            outcome.update(case=name, dimacs_sha256=cnf_digest)
        counts[outcome["result"]] += 1
        print(
            json.dumps(dict(graph=graph, label=label, **facts, **outcome)), flush=True
        )
    if expected is not None and counts != Counter(expected[2]):
        raise ValueError(f"Unexpected degree-{peak} actual-low census: {counts}")
    if manifest is not None and set(manifest) != generated:
        raise ValueError("Manifest differs from the set of open cases in the receipt")
    print(
        json.dumps(dict(counts=counts, rooted=len(rooted), sha256=digest)), flush=True
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path, nargs="+")
    parser.add_argument("--degree", type=int, choices=range(5, 11), required=True)
    parser.add_argument("--complete", action="store_true", help="require the complete receipt")
    archive_mode = parser.add_mutually_exclusive_group()
    archive_mode.add_argument("--emit-formulas", type=Path)
    archive_mode.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    replay(
        args.receipt,
        args.degree,
        emit_formulas=args.emit_formulas,
        manifest_path=args.manifest,
        require_complete=args.complete,
    )
