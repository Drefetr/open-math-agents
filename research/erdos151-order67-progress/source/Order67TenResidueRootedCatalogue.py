"""Rebuild the rooted (12, 26) completion catalogues used by Lean."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import re

from Order67ResidualRootCertificates import (
    ATLAS,
    allowed_indices,
    edge_count,
    has_edge,
    width_vectors,
)


ROOT = Path(__file__).resolve().parent
PREFIX = "Order67TenResidueRootedNumeric"
SOURCES = (
    f"{PREFIX}DegreeThree.lean",
    f"{PREFIX}DegreeFour.lean",
    f"{PREFIX}DegreeFourBase.lean",
    *(f"{PREFIX}56{part}.lean" for part in "ABCDEF"),
)


def outside_tests(outside_complement):
    labels = range(len(outside_complement))
    edges, misses = [], []
    for a, b in combinations(labels, 2):
        target = misses if has_edge(outside_complement, a, b) else edges
        target.append((1 << a) | (1 << b))
    triangles = [
        sum(1 << i for i in vertices)
        for vertices in combinations(labels, 3)
        if all(
            not has_edge(outside_complement, i, j) for i, j in combinations(vertices, 2)
        )
    ]
    return edges, misses, triangles


def completions(neighbors, widths, options, edges, misses):
    """Enumerate pair-feasible cut rows, without additional physical checks."""

    def compatible(i, left, j, right):
        if has_edge(neighbors, i, j):
            return all((left & right) & edge != edge for edge in edges)
        return all((left | right) & miss for miss in misses)

    complete = []
    assigned = {}

    def visit(domains):
        if not domains:
            complete.append(tuple(assigned[i] for i in range(len(neighbors))))
            return
        i = min(domains, key=lambda j: (len(domains[j]), j))
        for mask in domains[i]:
            assigned[i] = mask
            visit(
                {
                    j: [other for other in domain if compatible(i, mask, j, other)]
                    for j, domain in domains.items()
                    if j != i
                }
            )
        assigned.pop(i, None)

    visit({i: options[width] for i, width in enumerate(widths)})
    return sorted(complete)


def build_catalogue(levels):
    cases = {}
    packed_tables = {}
    for degree, outside_size in ((3, 8), (4, 7)):
        for outside_index in allowed_indices(levels[outside_size]):
            outside = levels[outside_size][outside_index]
            edges, misses, triangles = outside_tests(outside)
            masks = range(1 << outside_size)
            packed_tables[f"Common{outside_index}"] = sum(
                1 << mask
                for mask in masks
                if all(mask & edge != edge for edge in edges)
            )
            packed_tables[f"Touching{outside_index}"] = sum(
                1 << mask for mask in masks if all(mask & miss for miss in misses)
            )
            options = [[] for _ in range(outside_size + 1)]
            for mask in masks:
                if all(mask & triangle != triangle for triangle in triangles):
                    options[mask.bit_count()].append(mask)

            for neighbor_index in allowed_indices(levels[degree]):
                neighbors = levels[degree][neighbor_index]
                budget = 26 - degree - len(edges) - edge_count(neighbors)
                exact_widths = (
                    widths
                    for widths in width_vectors(outside_size, neighbors, budget)
                    if sum(widths) == budget
                )
                for position, widths in enumerate(exact_widths):
                    tag = f"{outside_index}_{neighbor_index}_{position}"
                    rows = completions(neighbors, widths, options, edges, misses)
                    cases[tag] = (degree, widths, rows)
    return cases, packed_tables


def read_lean_catalogue():
    declarations = {}
    blocks = {}
    profiles = {}
    packed_tables = {}
    for name in SOURCES:
        source = (ROOT / name).read_text(encoding="utf-8")
        for kind, tag, value in re.findall(
            r"^private def (block|catalogue)([\d_]+) : List \(List Nat\) :=\n(.*?)(?=\n\n)",
            source,
            re.MULTILINE | re.DOTALL,
        ):
            if kind == "block":
                if tag in blocks:
                    raise ValueError(f"Repeated Lean row block {tag}")
                blocks[tag] = list(map(tuple, json.loads(value)))
            else:
                if tag in declarations:
                    raise ValueError(f"Repeated Lean catalogue {tag}")
                declarations[tag] = (
                    []
                    if value.strip() == "[]"
                    else [
                        part.strip().removeprefix("block") for part in value.split("++")
                    ]
                )
        for tag, degree, widths in re.findall(
            r"^private theorem coverage([\d_]+) :\n[^\n]+\n"
            r"[^\n]+\(inCatalogue ([34]) catalogue\1\) (\[[\d, ]+\]) = true := by$",
            source,
            re.MULTILINE,
        ):
            if tag in profiles:
                raise ValueError(f"Repeated Lean width profile {tag}")
            profiles[tag] = (int(degree), tuple(json.loads(widths)))
        for tag, value in re.findall(
            r"\babbrev packed(\w+) : Nat := (\d+)$", source, re.MULTILINE
        ):
            if tag in packed_tables:
                raise ValueError(f"Repeated Lean packed table {tag}")
            packed_tables[tag] = int(value)

    if set(declarations) != set(profiles):
        raise ValueError("Lean catalogues and width profiles have different keys")
    used_blocks = [block for assigned in declarations.values() for block in assigned]
    if sorted(used_blocks) != sorted(blocks):
        raise ValueError("Lean catalogues must use each declared row block once")
    cases = {
        tag: (*profiles[tag], [row for block in assigned for row in blocks[block]])
        for tag, assigned in declarations.items()
    }
    return cases, packed_tables


def verify(expected, observed, description):
    bad = [
        tag
        for tag in sorted(expected.keys() | observed.keys())
        if expected.get(tag) != observed.get(tag)
    ]
    if bad:
        raise ValueError(f"{description} mismatch for {', '.join(bad)}")


def quartet_exits(levels, catalogues):
    """Independently check the bare-endpoint or independent-quartet condition."""
    exits = defaultdict(int)
    pairs = list(combinations(range(12), 2))
    for tag, (degree, _, rows) in catalogues.items():
        outside_index, neighbor_index, _ = map(int, tag.split("_"))
        outside_size = 11 - degree
        neighbors = levels[degree][neighbor_index]
        outside = levels[outside_size][outside_index]
        for cut in rows:
            adj = [0] * 12
            for i, j in pairs:
                if j == 11:
                    edge = i < degree
                elif j < degree:
                    edge = has_edge(neighbors, i, j)
                elif i < degree:
                    edge = bool(cut[i] & (1 << (j - degree)))
                else:
                    edge = not has_edge(outside, i - degree, j - degree)
                if edge:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i

            endpoints = {
                v
                for i, j in pairs
                if has_edge(adj, i, j) and not adj[i] & adj[j]
                for v in (i, j)
            }
            if len(endpoints) <= 5:
                continue
            if any(has_edge(adj, i, j) for i, j in combinations((0, 1, 2, degree), 2)):
                raise ValueError(f"Leaf {tag} at rows {cut} fails both checks")
            exits[outside_index, neighbor_index] += 1
    return exits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit-json",
        action="store_true",
        help="Emit the rebuilt cases and packed tables.",
    )
    args = parser.parse_args()
    levels = json.loads(ATLAS.read_bytes())["levels"]
    catalogues, tables = build_catalogue(levels)
    if args.emit_json:
        print(
            json.dumps(
                {"cases": catalogues, "packed_tables": tables},
                sort_keys=True,
                separators=(",", ":"),
            )
        )
        return

    observed_catalogues, observed_tables = read_lean_catalogue()
    verify(catalogues, observed_catalogues, "catalogue")
    verify(tables, observed_tables, "packed table")
    counts = defaultdict(lambda: [0, 0])
    for degree, _, rows in catalogues.values():
        counts[degree][0] += 1
        counts[degree][1] += len(rows)
    for degree, (widths, rows) in sorted(counts.items()):
        print(
            f"Degree {degree}: {widths} exact width profiles and {rows} pair-feasible completions"
        )
    print(f"Matched all {len(tables)} packed Lean pair tables.")
    for (outside, neighbors), count in sorted(
        quartet_exits(levels, catalogues).items()
    ):
        print(
            f"Independent quartet: {count} leaves for outside {outside}, neighbors {neighbors}"
        )


if __name__ == "__main__":
    main()
