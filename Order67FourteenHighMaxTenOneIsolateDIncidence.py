"""Replay the low-mask projection for the sole-isolate D-XII branch.

The input is a complete receipt from Order67FourteenHighMaxTenOneIsolateDRoots.
The replay checks the mask screen and can compare compact archived formulas
to regenerated cardinality requests and the archive's artifact hashes.
"""

import argparse
from collections import Counter
from functools import cache
import gzip
from hashlib import file_digest, sha256
import json
from pathlib import Path

from pysat.card import CardEnc, EncType

from Order67FourteenHighMaxTenOneIsolateDRoots import covered_xii_labels, fingerprint
from Order67FourteenHighMaxTenTenEightSpokes import terminal_choices
from Order67FourteenHighMaxTenThreeIsolatesSixSpoke import (
    Paired,
    low_pairings,
    pair_domains,
)
from Order67FourteenHighMaxTenThreeIsolatesTwelveIncidence import FullIncidence
from Order67FourteenHighMaxTenTwoSpokesTwelveNoDMaskPruning import row_masks
from Order67TerminalScreen import FLOOR, independent_masks, vertices


ROOT, MARK = 7, 13
MARK_BIT = 1 << MARK
ROOT_SUPPORT = ((1 << ROOT) - 1) | MARK_BIT
D, R = (10, 6), (9, 7)
KNOWN_LOW_GOOD = (D, R, (10, 5), (9, 6))
D_RANKS = ((11, 6, False), (12, 8, True))
EXPECTED_COUNTS = {"empty-pool": 337, "empty-row": 173, "paired-exit": 3, "open": 15}
OPEN_INDICES = (18, 34, 57, 67, 75, 82, 91, 103, 111, 117, 124, 461, 467, 474, 482)
OUTCOME_SHA256 = "dabd6e3f0fb748fd3b838d4ae22c031a20f961d4a96dd3252044df714c0c7234"


def projection_for(graph, label):
    adj, lows = (*graph, 0), (*label, 8)
    types = tuple((row.bit_count() + c, c) for row, c in zip(adj, lows, strict=True))
    pure = MARK_BIT | sum(1 << v for v, kind in enumerate(types) if kind in (D, R))
    record = (graph, (0,) * len(graph), 0, 1, label)
    choices = terminal_choices(record, independence=12, low_good_types=KNOWN_LOW_GOOD)
    good = choices.low_good | pure
    costs = tuple(
        14 - grade if pure & (1 << v) else 0 for v, (grade, _) in enumerate(types)
    )
    domains = {source: set() for source in choices.marks}
    for source, row in choices.options:
        support, order, raw_allowance, _, _ = row
        width = support.bit_count()
        if source == ROOT and (order != 12 or support != ROOT_SUPPORT):
            continue
        if source >= 0 and types[source] == D:
            if (order, width, bool(support & MARK_BIT)) not in D_RANKS:
                continue
        raw = 5 * (order - width) + sum(types[v][0] for v in vertices(support))
        known = raw - FLOOR[order] - raw_allowance
        ordinary_allowance = (
            17 * order - 134 - known - sum(costs[v] for v in vertices(support))
        )
        allowance = min(raw_allowance, ordinary_allowance)
        if allowance < 0:
            continue
        old = adj[source] if source >= 0 else 0
        lost = old & ~support
        moves = order - types[source][0] if source >= 0 else 0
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
    return MinimalPresence(graph, label, paired, good, pure) if paired else None


class MinimalPresence(FullIncidence):
    """Use one variable per occurring nonzero bare high-contact mask."""

    def __init__(self, graph, label, domains, good, pure):
        super().__init__(graph, label, domains, good, pure, pure, None, isolate_count=1)
        self.requests = []

    def retains_all_unhit(self, row):
        return all(pair & self.good for pair in row.pairs)

    def compulsory_pairs(self):
        # The sole isolate dominates. D and R also forbid an independent append.
        required = {(v, MARK) for v in vertices(self.good & ~MARK_BIT)}
        for a in vertices(self.pure & ~MARK_BIT):
            for b in vertices(self.good & ~MARK_BIT & ~(1 << a) & ~self.adj[a]):
                if self.adj[a] & self.adj[b]:
                    continue
                if all(
                    self.pure & ((1 << z) | (1 << b)) or self.adj[z] & self.adj[b]
                    for z in vertices(self.adj[a])
                ):
                    required.add(tuple(sorted((a, b))))
        return tuple(sorted(required))

    def add_common_lows(self):
        for a, b in self.compulsory_pairs():
            pool = [
                copies[0]
                for mask, copies in self.copies.items()
                if mask & (1 << a) and mask & (1 << b)
            ]
            if not pool:
                return a, b
            self.clauses.append(pool)
        return None

    def at_most(self, literals, bound, active=0):
        literals = list(literals)
        if bound < 0:
            self.clauses.append([-active] if active else [])
        elif bound < len(literals):
            self.requests.append(
                dict(input=literals, bound=bound, guard=active or None)
            )

    def add_low_copies(self):
        active = sum(1 << v for v, low in enumerate(self.lows) if low)
        for contact in independent_masks(self.adj, active):
            if not 1 <= contact.bit_count() <= 5:
                continue
            if any(
                not any(self.copy_bound(source, row, contact, 1) for row in options)
                for source, options in self.domains.items()
            ):
                continue
            item = self.ids.id()
            self.copies[contact] = (item,)
            self.rows.append((contact, item))
            for v in vertices(contact):
                self.by_high[v].append((contact, item))
        missing = self.add_common_lows()
        if missing is not None:
            return missing
        self.at_most([item for _, item in self.rows], 53)
        for v, low in enumerate(self.lows):
            self.at_most([item for _, item in self.by_high[v]], low)
            if low:
                self.clauses.append([item for _, item in self.by_high[v]])
        return None

    def add_pair_requirements(self, source, row, active):
        for pair in row.pairs:
            demand = pair & self.good
            self.clauses.append(
                [
                    -active,
                    *(
                        item
                        for contact, item in self.by_high[source]
                        if contact & demand == demand
                    ),
                ]
            )

    def add_terminals(self):
        for source, options in self.domains.items():
            selected = []
            for row in options:
                active = self.ids.id()
                selected.append(active)
                self.original_row_requirement(source, row, active)
            self.clauses.append(selected)

    def build_blueprint(self):
        missing = self.add_low_copies()
        if missing is not None:
            raise ValueError(f"Missing compulsory low pool {missing}")
        self.add_terminals()
        return dict(base=self.ids.top, plain=self.clauses, requests=self.requests)


def witness_prune(projection):
    active = sum(1 << v for v, low in enumerate(projection.lows) if low)
    masks = tuple(
        m for m in independent_masks(projection.adj, active) if 1 <= m.bit_count() <= 5
    )

    @cache
    def pool(must, avoids=0):
        return sum(
            1 << i
            for i, mask in enumerate(masks)
            if mask & must == must and not mask & avoids
        )

    pairs = projection.compulsory_pairs()
    required = tuple(pool((1 << a) | (1 << b)) for a, b in pairs)
    options = {
        v: tuple(row_masks(projection, v, row, masks, pool) for row in rows)
        for v, rows in projection.domains.items()
    }
    universe = (1 << len(masks)) - 1
    while True:
        for rows in options.values():
            possible = 0
            for row in rows:
                possible |= row.allows
            universe &= possible
        for pair, candidates in zip(pairs, required, strict=True):
            if not candidates & universe:
                return dict(result="empty-pool", pair=pair)
        remaining = {}
        for source, rows in options.items():
            remaining[source] = tuple(
                row
                for row in rows
                if all(
                    request & universe & row.allows
                    for request in (*required, *row.requests)
                )
            )
            if not remaining[source]:
                return dict(result="empty-row", source=source)
        if options == remaining:
            return dict(
                result="open",
                masks=universe.bit_count(),
                menus={v: len(rows) for v, rows in remaining.items()},
            )
        options = remaining


def minimal_blueprint(graph, label):
    """Return the regenerated base, plain clauses, and guarded requests for a case."""
    projection = projection_for(graph, label)
    if projection is None:
        raise ValueError("The case has empty paired-row domains")
    return projection.build_blueprint()


def blueprint_groups(blueprint):
    if set(blueprint) != {"base", "plain", "requests"}:
        raise ValueError("Expected base, plain clauses, and guarded requests")
    base = blueprint["base"]
    if type(base) is not int or base < 0:
        raise ValueError("Invalid blueprint base")

    def literal(value):
        if type(value) is not int or not 0 < abs(value) <= base:
            raise ValueError(f"Literal outside the signed primary namespace: {value}")
        return value

    plain = tuple(tuple(map(literal, clause)) for clause in blueprint["plain"])
    requests = []
    for request in blueprint["requests"]:
        if set(request) != {"input", "bound", "guard"}:
            raise ValueError("Invalid guarded request")
        inputs = tuple(map(literal, request["input"]))
        bound, guard = request["bound"], request["guard"]
        if type(bound) is not int or not 0 <= bound < len(inputs):
            raise ValueError(f"Invalid at-most bound: {bound}")
        requests.append((inputs, bound, None if guard is None else literal(guard)))
    return base, plain, tuple(requests)


def require_subblueprint(regenerated, archived):
    """Check exact base preservation and multiset inclusion of both constraint kinds."""
    full_base, full_plain, full_requests = blueprint_groups(regenerated)
    base, plain, requests = blueprint_groups(archived)
    if full_base != base:
        raise ValueError(
            f"Archived primary base {base} differs from regenerated {full_base}"
        )
    if Counter(plain) - Counter(full_plain):
        raise ValueError(
            "Archived plain clauses are not a subcollection of regenerated clauses"
        )
    if Counter(requests) - Counter(full_requests):
        raise ValueError(
            "Archived requests are not a subcollection of regenerated requests"
        )


def encode_dimacs(blueprint):
    """Encode the ordered blueprint with fresh PySAT sequential counter blocks."""
    top, plain, requests = blueprint_groups(blueprint)
    clauses = list(plain)
    for inputs, bound, guard in requests:
        counter = CardEnc.atmost(
            lits=inputs, bound=bound, top_id=top, encoding=EncType.seqcounter
        )
        top = max(top, counter.nv)
        clauses.extend(
            counter.clauses
            if guard is None
            else ([-guard, *c] for c in counter.clauses)
        )
    used_top = max((abs(lit) for clause in clauses for lit in clause), default=0)
    lines = [f"p cnf {used_top} {len(clauses)}"]
    lines.extend(" ".join(map(str, (*clause, 0))) for clause in clauses)
    return ("\n".join(lines) + "\n").encode("ascii")


def load_manifest(path):
    cases = json.loads(path.read_text(encoding="utf-8-sig"))["cases"]
    by_id = {case["id"]: case["artifacts"] for case in cases}
    if len(by_id) != len(cases):
        raise ValueError("Manifest contains duplicate case IDs")
    return by_id


def verify_archive(directory, case_id, regenerated, manifest=None):
    blueprint_path = directory / f"{case_id}.json"
    archived = json.loads(blueprint_path.read_text(encoding="utf-8-sig"))
    require_subblueprint(regenerated, archived)
    encoded = encode_dimacs(archived)
    cnf_path = directory / f"{case_id}.cnf"
    if encoded != cnf_path.read_bytes():
        raise ValueError(f"Regenerated DIMACS differs for {case_id}")
    if manifest is not None:
        if case_id not in manifest:
            raise ValueError(f"Manifest is missing {case_id}")
        artifacts = manifest[case_id]
        names = {artifact["file"] for artifact in artifacts}
        choices = (f"{case_id}.lrat", f"{case_id}.checked.lrat", f"{case_id}.lrat.gz")
        if len(names) != len(artifacts) or names not in (
            {blueprint_path.name, cnf_path.name, proof} for proof in choices
        ):
            raise ValueError(
                f"Manifest must bind the blueprint, DIMACS, and LRAT for {case_id}"
            )
        for artifact in artifacts:
            path = directory / artifact["file"]
            with path.open("rb") as file:
                digest = file_digest(file, "sha256").hexdigest()
            if digest != artifact["sha256"]:
                raise ValueError(f"Manifest hash mismatch for {path.name}")
            if path.suffix == ".gz":
                with gzip.open(path, "rb") as proof:
                    decoded = file_digest(proof, "sha256").hexdigest()
                if decoded != artifact.get("uncompressed_sha256"):
                    raise ValueError(
                        f"Uncompressed manifest hash mismatch for {path.name}"
                    )
    return sha256(encoded).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--case-index", type=int, action="append")
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--manifest", type=Path)
    args = parser.parse_args()
    labels = covered_xii_labels(args.receipt)
    if args.case_index and any(
        not 0 <= index < len(labels) for index in args.case_index
    ):
        parser.error("A case index is outside the verified XII receipt")
    selected = set(args.case_index) if args.case_index else None
    manifest = load_manifest(args.manifest) if args.manifest else None
    archive = args.archive or (args.manifest.parent if args.manifest else None)
    if (
        manifest is not None
        and selected is None
        and set(manifest) != {f"case-{index:03}" for index in OPEN_INDICES}
    ):
        raise ValueError("Full replay requires a manifest for exactly the open cases")
    counts = Counter()
    outcomes = []
    verified = []
    for index, (graph, label) in enumerate(labels):
        if selected is not None and index not in selected:
            continue
        projection = projection_for(graph, label)
        report = (
            witness_prune(projection)
            if projection is not None
            else dict(result="paired-exit")
        )
        result = report["result"]
        if (result == "open") != (index in OPEN_INDICES):
            raise ValueError(f"Unexpected low-mask result at case {index}: {result}")
        if result == "open" and archive is not None:
            case_id = f"case-{index:03}"
            report["DIMACS sha256"] = verify_archive(
                archive, case_id, projection.build_blueprint(), manifest
            )
            verified.append(case_id)
        counts[result] += 1
        outcomes.append(result)
        print(
            json.dumps(dict(index=index, graph=graph, label=label, **report)),
            flush=True,
        )
    digest = fingerprint(outcomes)
    if selected is None and (counts != EXPECTED_COUNTS or digest != OUTCOME_SHA256):
        raise ValueError(f"Unexpected full low-mask replay result: {counts}, {digest}")
    print(
        json.dumps(
            {"counts": counts, "outcome sha256": digest, "archives verified": verified}
        )
    )


if __name__ == "__main__":
    main()
