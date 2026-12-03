#!/usr/bin/env python3
"""Audit the pinned eleven-anchor replay without claiming a Lean certificate.

The reference profile enumerator uses histogram coordinates rather than the
upstream combinations-with-replacement enumeration. The graph check enumerates
every labelled graph at orders 4, 5 and 6, then compares its feasible edge masks
with independently expanded relabelling orbits of the upstream representatives.
The underlying graph-to-profile inequalities are assumptions of this audit.
"""

from __future__ import annotations

import argparse
from collections import Counter
from contextlib import redirect_stdout
import hashlib
import importlib
import io
from itertools import combinations, permutations
import json
from pathlib import Path
import platform
import sys


PINNED_COMMIT = "bd98292575188b4356e04fbd81075f715d67d508"
SOURCE_BLOBS = {
    "Order67ElevenAnchorCheck.py": "0761c162eef198c4525db0cd8fb16e3d7a1137da",
    "Order67FiveHighCheck.py": "2c6b57aa3b88402ebe9e8bc982dd42ba096289b8",
    "Order67FourHighCheck.py": "52c4619bd6959164e1af204e33997e77885bd2b4",
    "Order67PackingCheck.py": "9823dc236e15353219b54639767662e431d2be78",
    "Order67SaturatedCheck.py": "acd2a492af6d6cebac5adb7d7cac969f5a2c90b0",
    "Order67SevenHighCheck.py": "4f3271cf2f980fb11784b76bbca905bfa9bdf8ce",
    "Order67SixHighCheck.py": "beed37b4b74e694507a61476b5e941fc0ef2480f",
    "Order67ThreeHighCheck.py": "ad1674ad76ebd21bfc4f50c96dcd0cb6e28c3c59",
}
EXPECTED_SURVIVOR = (73, 5, 5, (0, 2, 0, 9), (31, 31), 45, 45)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def input_manifest(source_root):
    result = []
    for name, expected in sorted(SOURCE_BLOBS.items()):
        data = (source_root / name).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual == expected, f"Pinned Git blob mismatch: {name}")
        result.append({"path": name, "git_blob_sha1": actual,
                       "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})
    return result


def reference_profiles():
    """Independently implement the declared numerical screen in histogram form.

    The Ramsey range z<=8, elementary edge floor, cross-edge lower bounds and
    uniqueness credits are inputs, not mathematical conclusions of this code.
    """
    result = set()
    for n0 in range(12):
        for n1 in range(12 - n0):
            for n2 in range(12 - n0 - n1):
                n3 = 11 - n0 - n1 - n2
                counts = (n0, n1, n2, n3)
                private = n1 + 2 * n2 + 3 * n3
                groups = tuple(p for p, count in enumerate(counts) for _ in range(count))
                for z in range(9):
                    covered = 56 - z
                    effective = 2 * covered - private
                    if private > covered or effective > 73:
                        continue
                    costs = (0, 0, max(0, z - 3), max(z, 2 * z - 6))
                    base_total = sum(c * n for c, n in zip(costs, counts))
                    q, r = divmod(z, 2)
                    edge_floor = max(q * (q - 1) + q * r + int(q + r >= 4),
                                     (z * max(0, z - 4) + 1) // 2)
                    # Keep the source screen's full numerical edge interval;
                    # feasibility as an actual graph is checked in the next layer.
                    for e in range(edge_floor, (12 * z - base_total) // 2 + 1):
                        corrected = list(costs)
                        if (z, e) == (6, 6):
                            corrected[3] = 7
                        credits = (
                            max(0, 1 - max(0, z - 12 - corrected[0]),
                                2 - max(0, z - 12 - corrected[0])),
                            max(0, 1 - max(0, z - 6 - corrected[1]),
                                2 - max(0, z - 5 - corrected[1])),
                            max(0, 1 - max(0, z - 2 - corrected[2])),
                            0,
                        )
                        credit = sum(c * n for c, n in zip(credits, counts))
                        cross = sum(c * n for c, n in zip(corrected, counts))
                        slack = 12 * z - 2 * e - cross - max(0, z - credit)
                        if slack >= 0:
                            result.add((effective, z, e, groups, credit, slack))
    return result


def reference_labelled_graphs(n):
    """All labelled K4-free graphs with no independent triple, by edge masks."""
    pairs = list(combinations(range(n), 2))
    by_edges = {e: set() for e in range(len(pairs) + 1)}
    triples = tuple(combinations(range(n), 3))
    quads = tuple(combinations(range(n), 4))
    for mask in range(1 << len(pairs)):
        matrix = [[False] * n for _ in range(n)]
        for bit, (u, v) in enumerate(pairs):
            if (mask >> bit) & 1:
                matrix[u][v] = matrix[v][u] = True
        if any(not (matrix[a][b] or matrix[a][c] or matrix[b][c])
               for a, b, c in triples):
            continue
        if any(all(matrix[u][v] for u, v in combinations(quad, 2)) for quad in quads):
            continue
        by_edges[mask.bit_count()].add(mask)
    return by_edges


def labelled_orbit(n, edges):
    """Expand a representative with independently computed edge-index maps."""
    pairs = list(combinations(range(n), 2))
    indices = {pair: i for i, pair in enumerate(pairs)}
    orbit = set()
    for relabel in permutations(range(n)):
        mask = 0
        for u, v in edges:
            a, b = sorted((relabel[u], relabel[v]))
            mask |= 1 << indices[a, b]
        orbit.add(mask)
    return orbit


def orbit_coverage(n, edge_lists, expected):
    covered = set()
    records = []
    for edges in edge_lists:
        orbit = labelled_orbit(n, edges)
        require(not covered.intersection(orbit), "Duplicate isomorphism class")
        require(orbit <= expected, "Representative orbit contains an infeasible graph")
        covered.update(orbit)
        records.append({"canonical_edge_mask": min(orbit), "orbit_size": len(orbit)})
    require(covered == expected,
            f"Incomplete residual coverage: missing {len(expected - covered)} labelled graphs")
    return sorted(records, key=lambda x: x["canonical_edge_mask"])


def require_rejected(callback, label):
    try:
        callback()
    except ValueError:
        return {"check": label, "rejected": True}
    raise ValueError(f"Deliberate fault was not detected: {label}")


def run(source_root, output_dir):
    require(sys.flags.optimize == 0,
            "Use ordinary Python; upstream checks contain assertions and must not run with -O.")
    sources = input_manifest(source_root)
    sys.path.insert(0, str(source_root))
    upstream = importlib.import_module("Order67ElevenAnchorCheck")
    for name in SOURCE_BLOBS:
        loaded = sys.modules.get(name[:-3])
        require(loaded is not None and Path(loaded.__file__).resolve() == source_root / name,
                f"Import did not resolve to the pinned source: {name}")

    profiles = upstream.rows(11, 73, upstream.eleven_residual_edge_floor,
                             upstream.eleven_private_group_cost)
    reference = reference_profiles()
    require(profiles == reference, "Independent histogram profile enumeration disagrees")
    require(Counter(row[0] for row in profiles) == {71: 1, 72: 10, 73: 41},
            "Unexpected effective-sum profile counts")
    ranges = sorted({(row[1], row[2]) for row in profiles})
    orders = sorted({n for n, _ in ranges})
    require(orders == [4, 5, 6], "Unexpected residual order")
    labelled = {n: reference_labelled_graphs(n) for n in orders}
    residual_evidence = []
    edge_lists = {}
    for n, e in ranges:
        reps = upstream.residuals(n, e)
        edge_lists[n, e] = tuple(tuple(edges) for _, edges in reps)
        orbits = orbit_coverage(n, edge_lists[n, e], labelled[n][e])
        residual_evidence.append({"vertices": n, "edges": e,
                                  "labelled_graph_count": len(labelled[n][e]),
                                  "isomorphism_class_count": len(reps), "orbits": orbits})

    sample = edge_lists[5, 5]
    fault_checks = [
        require_rejected(lambda: orbit_coverage(5, sample[1:], labelled[5][5]),
                         "omitting_a_residual_representative"),
        require_rejected(lambda: orbit_coverage(5, sample + sample[:1], labelled[5][5]),
                         "duplicating_a_residual_isomorphism_class"),
    ]
    survivors = set()
    scan_records = []
    for effective, z, e, groups, credit, slack in sorted(profiles):
        histogram = tuple(groups.count(size) for size in range(4))
        graph_count = 0
        local_count = 0
        for adj, edges in upstream.residuals(z, e):
            graph_count += 1
            for links, cost, budget in upstream.scan(z, e, groups, adj, edges):
                local_count += 1
                survivors.add((effective, z, e, histogram, links, cost, budget))
                require(z == 5 and links == (31, 31), "Unexpected surviving link pattern")
                require(not any(all(adj[u] & (1 << v) for u, v in combinations(t, 2))
                                for t in combinations(range(z), 3)),
                        "Survivor residual is not triangle-free")
        scan_records.append({"effective_sum": effective, "vertices": z, "edges": e,
                             "private_group_histogram": list(histogram),
                             "credit": credit, "slack": slack,
                             "residual_classes_scanned": graph_count,
                             "local_survivor_occurrences": local_count})
    require(survivors == {EXPECTED_SURVIVOR}, "Unexpected complete local survivor set")

    # Run the original public entry point as well; this preserves its own checks
    # and text output in addition to the instrumented evidence above.
    stdout = io.StringIO()
    with redirect_stdout(stdout):
        upstream.main()

    evidence = {
        "schema_version": 1,
        "evidence_kind": "computational_replay_and_differential_coverage_audit",
        "is_lean_certificate": False,
        "pinned_repository": "Drefetr/open-math-agents",
        "pinned_commit": PINNED_COMMIT,
        "inputs": sources,
        "profile_enumeration": {"count": len(profiles),
                                "effective_sum_counts": {"71": 1, "72": 10, "73": 41},
                                "reference_method": "independent_histogram_enumeration",
                                "exact_match": True},
        "residual_coverage": {
            "orders": orders,
            "all_labelled_graphs_tested": sum(1 << (n * (n - 1) // 2) for n in orders),
            "property": "K4-free and no independent triple",
            "method": "all labelled edge masks versus expanded canonical-representative orbits",
            "ranges": residual_evidence,
            "fault_detection": fault_checks,
        },
        "local_scan": {"profiles": scan_records,
                       "survivors": [list(row) for row in sorted(survivors)],
                       "original_main_passed": True},
        "mathematical_status": {
            "graph_to_numerical_profile_soundness": "not certified by this audit",
            "ordinary_link_and_private_group_pruning_soundness": "not certified by this audit",
            "residual_canonicalization": "exhaustively cross-checked at the listed ranges",
            "last_survivor": "requires the graph-level erase-two/add-five lemma",
            "at_most_thirteen_high_theorem": "not proved by this audit",
            "external_catalogue_files_used": [],
        },
    }
    output_dir.mkdir(parents=True, exist_ok=True)
    write_json(output_dir / "eleven_anchor_evidence.json", evidence)
    write_json(output_dir / "numerical_profiles.json", [
        {"effective_sum": effective, "z": z, "e": e,
         "counts": [groups.count(size) for size in range(4)],
         "credit": credit, "slack": slack}
        for effective, z, e, groups, credit, slack in sorted(profiles)
    ])
    (output_dir / "upstream_replay.log").write_text(stdout.getvalue(), encoding="utf-8")
    write_json(output_dir / "run_metadata.json", {
        "python_version": platform.python_version(), "python_implementation": platform.python_implementation(),
        "python_optimization": sys.flags.optimize, "source_root": str(source_root),
        "command": [sys.executable, "-B", str(Path(__file__).resolve()),
                    "--source-root", str(source_root), "--output-dir", str(output_dir)],
    })
    manifest = {
        "schema_version": 1, "pinned_commit": PINNED_COMMIT,
        "check": "eleven_anchor_52_profile_replay",
        "source_inputs": sources,
        "audit_script": {"path": Path(__file__).name,
                         "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
        "outputs": [{"path": name, "sha256": hashlib.sha256((output_dir / name).read_bytes()).hexdigest()}
                    for name in ("eleven_anchor_evidence.json", "numerical_profiles.json", "upstream_replay.log")],
        "expected": {"profiles": 52, "labelled_graphs_tested": 33856,
                     "residual_ranges": 11, "distinct_local_survivor_patterns": 1},
        "unproved_bridges": ["actual graph to numerical profile",
                             "necessity of all ordinary-link and private-group pruning rules",
                             "encoding of last survivor into the graph-level safe-set lemma"],
        "is_formal_proof_certificate": False,
    }
    write_json(output_dir / "manifest.json", manifest)
    print(stdout.getvalue(), end="")
    print(f"Independent histogram profile check: {len(profiles)} exact matches")
    print(f"Residual coverage: 33,856 labelled graphs, {len(ranges)} edge ranges, exact orbit matches")
    print("Deliberately missing and duplicated representatives: both rejected")
    print("Evidence is computational; the stated graph-to-encoding bridges remain open.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    run(args.source_root.resolve(), args.output_dir.resolve())


if __name__ == "__main__":
    main()
