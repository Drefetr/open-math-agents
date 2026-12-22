"""Generate the checked row/pair replay from a twelve-vertex (4,4) graph6 atlas."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from gzip import open as gzip_open
from itertools import combinations
from pathlib import Path

from Order67PackingCheck import graph6_neighbors


NEAR = (18, 5, 10, 20, 9)
WIDTHS = ((4, 2, 2, 2, 2), (3, 3, 2, 2, 2), (3, 2, 3, 2, 2))
PREFIX = "Order67FourFiveEighteenEdge49Far27Replay"


@dataclass
class ReplayRecord:
    index: int
    rows: tuple[int, ...]
    selections: list[list[int]]
    tables: tuple[int, int, int]
    options: list[list[int]]


def adjacent(rows: tuple[int, ...], a: int, b: int) -> bool:
    return bool(rows[a] & (1 << b))


def read_exteriors(path: Path) -> list[tuple[str, tuple[int, ...]]]:
    """Keep the 27-edge graphs and sort their exact graph6 labels."""
    open_atlas = gzip_open if path.suffix == ".gz" else open
    entries = []
    with open_atlas(path, "rb") as archive:
        for line in archive:
            raw = line.strip()
            if len(raw) != 12 or raw[0] != 75:
                continue
            if sum((digit - 63).bit_count() for digit in raw[1:]) == 27:
                entries.append(
                    (raw.decode("ascii"), tuple(graph6_neighbors(raw, 12, 27)))
                )
    if len(entries) != 177 or len({code for code, _ in entries}) != 177:
        raise ValueError(
            "The atlas must contain exactly 177 distinct exterior labels at 27 edges."
        )
    return sorted(entries)


def pair_tables(far: tuple[int, ...]) -> tuple[bytearray, bytearray, list[list[int]]]:
    """Mirror the three packed Lean predicates on exterior masks."""
    triangles, independent_triples = [], []
    for triple in combinations(range(12), 3):
        edges = sum(adjacent(far, a, b) for a, b in combinations(triple, 2))
        mask = sum(1 << i for i in triple)
        if edges == 3:
            triangles.append(mask)
        elif edges == 0:
            independent_triples.append(mask)
    common = bytearray(1 << 12)
    touching = bytearray(1 << 12)
    common[0] = 1
    options: list[list[int]] = [[] for _ in range(13)]
    for mask in range(1 << 12):
        if mask:
            first = mask & -mask
            rest = mask ^ first
            common[mask] = common[rest] and not (far[first.bit_length() - 1] & rest)
        touching[mask] = all(mask & triple for triple in independent_triples)
        width = mask.bit_count()
        if all(mask & triangle != triangle for triangle in triangles):
            options[width].append(mask)
    return common, touching, options


def selected_rows(
    widths: tuple[int, ...],
    common: bytearray,
    touching: bytearray,
    options: list[list[int]],
) -> list[int]:
    """Choose a smallest excluded subset of near rows."""

    def has_completion(domains: dict[int, list[int]]) -> bool:
        if not domains:
            return True
        i = min(domains, key=lambda row: (len(domains[row]), row))
        for mask in domains[i]:
            remaining = {}
            for j, domain in domains.items():
                if j == i:
                    continue
                if adjacent(NEAR, i, j):
                    filtered = [
                        candidate for candidate in domain if common[mask & candidate]
                    ]
                else:
                    filtered = [
                        candidate for candidate in domain if touching[mask | candidate]
                    ]
                if not filtered:
                    break
                remaining[j] = filtered
            else:
                if has_completion(remaining):
                    return True
        return False

    for size in range(2, len(NEAR) + 1):
        for subset in combinations(range(len(NEAR)), size):
            if not has_completion({i: options[widths[i]] for i in subset}):
                return sorted(subset, key=lambda i: (len(options[widths[i]]), i))
    raise ValueError(f"Unexcluded five-cycle width profile {widths}")


def format_group(records: list[ReplayRecord]) -> tuple[str, str]:
    first = records[0].index
    module = f"{PREFIX}{first:03d}"
    group = f"eighteenEdge49Far27Group{first:03d}"
    lines = [
        "import Order67FourFiveEighteenEdge49Far27Case",
        "",
        "/-! Generated certificates for one group of labeled 27-edge exteriors. -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 0",
        "",
    ]
    definitions, theorems = [], []
    for record in records:
        index = record.index
        definition = f"case{index:03d}"
        tables = f"table{index:03d}"
        options = f"options{index:03d}"
        theorem = f"{definition}_checked"
        table_bits = ", ".join(map(hex, record.tables))
        definitions.append(definition)
        theorems.append(theorem)
        lines.extend(
            [
                f"private def {definition} : EighteenEdge49Far27Case :=",
                f"  ⟨#{list(record.rows)}, #{record.selections}⟩",
                "",
                f"private def {tables} : RootedCutPackedTables := ⟨{table_bits}⟩",
                "",
                f"private theorem {tables}_checked : rootedCutPackedTables 12 {definition}.rows = {tables} := by",
                "  decide +kernel",
                "",
                f"private def {options} : Array (List Nat) := #{record.options}",
                "",
                f"private theorem {options}_checked :",
                f"    rootedCutPackedOptions {tables} (rootedCutMaskOptions 12) = {options} := by",
                "  decide +kernel",
                "",
                f"private theorem {theorem} : eighteenEdge49Far27CaseCheck {definition} = true := by",
                f"  simp only [eighteenEdge49Far27CaseCheck, {tables}_checked, {options}_checked]",
                "  decide +kernel",
                "",
            ]
        )
    data_text = ", ".join(definitions)
    theorem_text = ", ".join(theorems)
    lines.extend(
        [
            f"def {group} : List EighteenEdge49Far27Case := [{data_text}]",
            "",
            f"theorem {group}_checked : {group}.all eighteenEdge49Far27CaseCheck = true := by",
            f"  simp only [{group}, List.all_cons, List.all_nil, {theorem_text}, Bool.true_and]",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return module, "\n".join(lines)


def format_assembly(modules: list[str]) -> str:
    groups = [f"eighteenEdge49Far27Group{module[-3:]}" for module in modules]
    names = " ++\n  ".join(groups)
    checks = ",\n    ".join(f"{group}_checked" for group in groups)
    imports = "\n".join(f"import {module}" for module in modules)
    return f"""{imports}

/-! Checked crossing exits for all listed 27-edge exteriors. -/
namespace Erdos151.Order67

set_option maxRecDepth 20000 in
def eighteenEdge49Far27Cases : List EighteenEdge49Far27Case :=
  {names}

def eighteenEdge49Far27Labels : List (Array Nat) := eighteenEdge49Far27Cases.map (·.rows)

set_option maxRecDepth 20000 in
theorem eighteen_edge49_far27_label_count : eighteenEdge49Far27Labels.length = 177 := rfl

theorem eighteen_edge49_far27_cases_checked :
    eighteenEdge49Far27Cases.all eighteenEdge49Far27CaseCheck = true := by
  simp only [eighteenEdge49Far27Cases, List.all_append, Bool.true_and,
    {checks}]

theorem eighteen_edge49_far27_label_has_check {{far : Array Nat}} (h : far ∈ eighteenEdge49Far27Labels) :
    ∃ data : EighteenEdge49Far27Case, data.rows = far ∧ eighteenEdge49Far27CaseCheck data = true := by
  obtain ⟨data, hd, he⟩ := List.mem_map.mp h
  exact ⟨data, he, List.all_eq_true.mp eighteen_edge49_far27_cases_checked data hd⟩

end Erdos151.Order67
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--chunk-size", type=int, default=12)
    parser.add_argument("--one-label", type=int)
    args = parser.parse_args()
    if args.chunk_size <= 0:
        parser.error("--chunk-size must be positive")
    if args.one_label is not None and not 0 <= args.one_label < 177:
        parser.error("--one-label must be between 0 and 176 inclusive")

    labels = read_exteriors(args.atlas)
    indices = range(len(labels)) if args.one_label is None else [args.one_label]
    records = []
    tally = Counter()
    for index in indices:
        _, rows = labels[index]
        common, touching, options = pair_tables(rows)
        selections = [
            selected_rows(widths, common, touching, options) for widths in WIDTHS
        ]
        tables = (
            sum(1 << mask for group in options for mask in group),
            sum(1 << mask for mask, valid in enumerate(common) if valid),
            sum(1 << mask for mask, valid in enumerate(touching) if valid),
        )
        tally.update(map(len, selections))
        records.append(ReplayRecord(index, rows, selections, tables, options))
    if args.one_label is None and tally != {2: 273, 4: 246, 5: 12}:
        raise ValueError(f"The selected-row case counts changed: {dict(tally)}")

    args.output.mkdir(parents=True, exist_ok=True)
    modules = []
    for start in range(0, len(records), args.chunk_size):
        module, source = format_group(records[start : start + args.chunk_size])
        modules.append(module)
        (args.output / f"{module}.lean").write_text(
            source, encoding="utf-8", newline="\n"
        )
    if args.one_label is None:
        (args.output / f"{PREFIX}.lean").write_text(
            format_assembly(modules), encoding="utf-8", newline="\n"
        )
    print(
        f"Generated {len(records)} exterior labels and {sum(tally.values())} selected-row checks."
    )


if __name__ == "__main__":
    main()
