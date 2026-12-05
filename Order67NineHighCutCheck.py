"""Generate untrusted masks and obstruction trees for the nine-high checker.

The direct certificates fail throughout the initial spoke interval. The
colored certificates divide that interval and provide the optimistic support
menu for kernel validation. Numerical declarations use local adjacency rows.
Separate alignment declarations check those rows against the official Lean
atlas table, avoiding its evaluation during obstruction checks.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

from Order67EightHighCutCheck import Leaf, Split, Support, leaves, render_tree


ATLAS = Path(__file__).with_name("Order67TriangleFreeAtlasNineLevel9.lean")
ATLAS_SIZE = 1897
DIRECT_FIRST_GROUP_SIZE = 64
DIRECT_GROUP_SIZE = 192
COLORED_FIRST_GROUP_SIZE = 6
COLORED_GROUP_SIZE = 18
KERNEL_BLOCK_SIZE = 8
VERTICES = tuple(range(9))
FULL = (1 << len(VERTICES)) - 1
PAIRS = tuple((u, v, (1 << u) | (1 << v)) for u, v in combinations(VERTICES, 2))
TRIPLES = tuple((vs, sum(1 << v for v in vs)) for vs in combinations(VERTICES, 3))
SUBSETS = tuple(
    (m, tuple(v for v in VERTICES if m & (1 << v)))
    for m in range(FULL + 1)
    if m.bit_count() >= 4
)


def read_atlas() -> list[tuple[int, ...]]:
    rows = [
        tuple(int(n) for n in row.split(","))
        for row in re.findall(r"#\[(\d+(?:,\s+\d+){8})\]", ATLAS.read_text(encoding="utf-8"))
    ]
    if len(rows) != ATLAS_SIZE:
        raise ValueError(f"expected {ATLAS_SIZE} atlas rows, got {len(rows)}")
    for row in rows:
        for v, neighbors in enumerate(row):
            reverse = sum(((row[w] >> v) & 1) << w for w in VERTICES)
            if neighbors != reverse or neighbors & (1 << v):
                raise ValueError(f"not a simple-graph row: {row}")
    return rows


def support_menu(
    row: tuple[int, ...], degrees: tuple[int, ...], upper: tuple[int, ...]
) -> tuple[Support, ...]:
    result = []
    for mask, vertices in SUBSETS:
        if any(row[v] & mask for v in vertices):
            continue
        contacts = tuple((neighbors & mask).bit_count() for neighbors in row)
        low_capacity = 5 * (9 - len(vertices))
        effective = low_capacity + sum(min(2, contacts[v]) for v in VERTICES if not mask & (1 << v))
        if effective + sum(upper[v] for v in vertices) >= 52:
            result.append(
                Support(
                    mask,
                    vertices,
                    contacts,
                    effective,
                    low_capacity + sum(degrees[v] for v in vertices),
                )
            )
    return tuple(result)


def avoidance_bits(menu: tuple[Support, ...]) -> int:
    """Record which forbidden masks can be avoided by a candidate."""
    result = 0
    for support in menu:
        available = FULL ^ support.mask
        omitted = available
        while omitted:
            result |= 1 << omitted
            omitted = (omitted - 1) & available
    return result


def choose_failure(
    row: tuple[int, ...],
    degrees: tuple[int, ...],
    low: tuple[int, ...],
    high: tuple[int, ...],
    menu: tuple[Support, ...],
    avoided: int,
) -> Leaf | None:
    for vertices, forbidden in TRIPLES:
        if any(low[v] == 6 for v in vertices) and not avoided & (1 << forbidden):
            return Leaf("triple", vertices)
    for v, w, forbidden in PAIRS:
        required = max(low[v], low[w]) == 6 or (
            not row[v] & (1 << w) and max(low[v], low[w]) >= 3
        )
        if required and not avoided & (1 << forbidden):
            return Leaf("pair", (v, w))
    for v in VERTICES:
        if not avoided & (1 << (1 << v)):
            return Leaf("single", (v,))
    for v in VERTICES:
        if low[v] + degrees[v] < 7:
            continue
        if not any(not s.mask & (1 << v) and s.retains(v, degrees[v], high) for s in menu):
            return Leaf("retain", (v,))
    return None


def build_tree(
    row: tuple[int, ...],
    degrees: tuple[int, ...],
    menu: tuple[Support, ...],
    lower: tuple[int, ...],
    upper: tuple[int, ...],
) -> Leaf | Split:
    @cache
    def candidates(high: tuple[int, ...]) -> tuple[tuple[Support, ...], int]:
        valid = tuple(s for s in menu if s.effective(high) >= 52)
        return valid, avoidance_bits(valid)

    @cache
    def failure(low: tuple[int, ...], high: tuple[int, ...]) -> Leaf | None:
        valid, avoided = candidates(high)
        return choose_failure(row, degrees, low, high, valid, avoided)

    def search(low: tuple[int, ...], high: tuple[int, ...]) -> Leaf | Split:
        obstruction = failure(low, high)
        if obstruction is not None:
            return obstruction
        best_score = (-1, -1)
        best = None
        for v in VERTICES:
            if low[v] == high[v]:
                continue
            bottom = high[:v] + (low[v],) + high[v + 1 :]
            top = low[:v] + (high[v],) + low[v + 1 :]
            bottom_fails = failure(low, bottom) is not None
            top_fails = failure(top, high) is not None
            removed = len(candidates(high)[0]) - len(candidates(bottom)[0])
            score = (bottom_fails + top_fails, removed)
            if score > best_score:
                best_score = score
                best = (v, bottom, top)
            if bottom_fails and top_fails:
                break
        if best is None:
            raise ValueError(f"unexcluded graph and spokes: {row}, {low}")
        v, bottom, top = best
        return Split(v, search(low, bottom), search(top, high))

    return search(lower, upper)


def build_certificates() -> tuple[list[str], list[int], Counter[str], int]:
    certificates = []
    colored = []
    categories: Counter[str] = Counter()
    total_leaves = 0
    for i, row in enumerate(read_atlas()):
        degrees = tuple(n.bit_count() for n in row)
        if max(degrees) > 7:
            certificates.append(f"  .degree {degrees.index(8)},")
            categories["degree"] += 1
            continue
        lower = tuple(max(0, 6 - d) for d in degrees)
        upper = tuple(min(6, 7 - d) for d in degrees)
        menu = support_menu(row, degrees, upper)
        tree = build_tree(row, degrees, menu, lower, upper)
        if isinstance(tree, Leaf):
            text = render_tree(tree, "")
            certificates.append(f"  .direct ({text}),")
            categories[tree.kind] += 1
        else:
            colored.append(i)
            total_leaves += leaves(tree)
            masks = ", ".join(str(s.mask) for s in menu)
            certificates.append(f"  .colored [{masks}]\n    ({render_tree(tree, '      ')}),")
            categories["colored"] += 1
    return certificates, colored, categories, total_leaves


def render_row(row: tuple[int, ...]) -> str:
    return "#[" + ", ".join(map(str, row)) + "]"


def render_pilot(certificates: list[str], colored: list[int], rows: list[tuple[int, ...]]) -> str:
    limit = 32
    indices = [*range(limit), *(i for i in colored[:4] if i >= limit)]
    lines = [
        "import Order67NineHighCutCore",
        "",
        "namespace Erdos151.Order67",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 0",
        "",
        "private def pilotRecords : Array (Nat × Array Nat × NineHighAtlasCertificate) := #[",
        *(f"  ({i}, {render_row(rows[i])}, {certificates[i].strip().removesuffix(',')})," for i in indices),
        "]",
        "",
        "private def pilotCheck (j : Nat) : Bool :=",
        "  let (_, rows, cert) := pilotRecords[j]?.getD (0, #[], .degree 0)",
        "  cert.check rows",
        "",
    ]
    for block, start in enumerate(range(0, len(indices), 8)):
        width = min(8, len(indices) - start)
        lines.extend(
            [
                f"private theorem pilotBlock{block} :",
                f"    ∀ j : Fin {width}, pilotCheck ({start} + j.val) = true := by decide +kernel",
                "",
            ]
        )
    lines.extend(["end Erdos151.Order67", ""])
    return "\n".join(lines)


def render_catalog(colored: list[int]) -> str:
    values = ", ".join(map(str, colored))
    return f"""\
/- Generated by Order67NineHighCutCheck.py. -/
import Order67NineHighCutCore

namespace Erdos151.Order67

def nineHighColoredIndices : List Nat := [{values}]

def nineHighDirectOrListed (i : Nat) (rows : Array Nat) : Option NineHighAtlasCertificate → Bool
  | some cert => cert.check rows
  | none => decide (i ∈ nineHighColoredIndices)

theorem nine_high_direct_or_listed_sound {{i : Nat}} {{rows : Array Nat}} {{cert : Option NineHighAtlasCertificate}}
    (hCheck : nineHighDirectOrListed i rows cert = true)
    (c : Fin 9 → Nat)
    (hColored : i ∈ nineHighColoredIndices → ¬ NineHighProjectedProfile (atlasGraphOfRows rows) c) :
    ¬ NineHighProjectedProfile (atlasGraphOfRows rows) c := by
  cases cert with
  | none => exact hColored (of_decide_eq_true hCheck)
  | some cert => exact nine_high_atlas_certificate_sound hCheck c

theorem nine_high_checked_block {{p : Nat → Bool}} {{base len i : Nat}}
    (h : ∀ j : Fin len, p (base + j.val) = true)
    (hLo : base ≤ i) (hHi : i < base + len) : p i = true := by
  have hCheck := h ⟨i - base, by omega⟩
  change p (base + (i - base)) = true at hCheck
  simpa [Nat.add_sub_of_le hLo] using hCheck

end Erdos151.Order67
"""


def module_header(module: str) -> list[str]:
    return [
        "/- Generated by Order67NineHighCutCheck.py. -/",
        f"import {module}",
        "",
        "namespace Erdos151.Order67",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 0",
        "",
    ]


def render_direct_group(
    group: int, first: int, stop: int, certificates: list[str], colored_set: set[int],
    rows: list[tuple[int, ...]],
) -> str:
    size = stop - first
    blocks = [(start, min(KERNEL_BLOCK_SIZE, size - start)) for start in range(0, size, KERNEL_BLOCK_SIZE)]
    lines = module_header("Order67NineHighCutCatalog")
    lines.append("private def groupRecords : Array (Array Nat × Option NineHighAtlasCertificate) := #[")
    for i in range(first, stop):
        cert = "none" if i in colored_set else f"some ({certificates[i].strip().removesuffix(',')})"
        lines.append(f"  ({render_row(rows[i])}, {cert}),")
    lines.extend(
        [
            "]",
            "",
            f"def nineHighRowsAt{group:02d} (j : Nat) : Array Nat := (groupRecords[j]?.getD (#[], none)).1",
            "",
            "private def groupCheck (j : Nat) : Bool :=",
            "  let (rows, cert) := groupRecords[j]?.getD (#[], none)",
            f"  nineHighDirectOrListed ({first} + j) rows cert",
            "",
        ]
    )
    for block, (start, length) in enumerate(blocks):
        lines.extend(
            [
                f"private theorem groupBlock{block} :",
                f"    ∀ j : Fin {length}, groupCheck ({start} + j.val) = true := by decide +kernel",
                "",
            ]
        )
    lines.append(f"private theorem groupChecked (j : Nat) (hj : j < {size}) : groupCheck j = true := by")
    for block, (start, length) in enumerate(blocks[:-1]):
        lines.append(f"  by_cases h{block} : j < {start + length}")
        lines.append(f"  · exact nine_high_checked_block groupBlock{block} (by omega) (by omega)")
    lines.extend(
        [
            f"  exact nine_high_checked_block groupBlock{len(blocks) - 1} (by omega) (by omega)",
            "",
            f"theorem nine_high_direct_group_{group} (i : Nat) (hLo : {first} ≤ i) (hHi : i < {stop})",
            f"    (rows : Array Nat) (hRows : nineHighRowsAt{group:02d} (i - {first}) = rows) (c : Fin 9 → Nat)",
            "    (hColored : i ∈ nineHighColoredIndices → ¬ NineHighProjectedProfile (atlasGraphOfRows rows) c) :",
            "    ¬ NineHighProjectedProfile (atlasGraphOfRows rows) c := by",
            f"  let record := groupRecords[i - {first}]?.getD (#[], none)",
            f"  have hLocal := groupChecked (i - {first}) (by omega)",
            "  have hCheck : nineHighDirectOrListed i record.1 record.2 = true := by",
            "    simpa only [groupCheck, record, Nat.add_sub_of_le hLo] using hLocal",
            "  change record.1 = rows at hRows",
            "  rw [hRows] at hCheck",
            "  exact nine_high_direct_or_listed_sound hCheck c hColored",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def render_colored_group(
    group: int, start: int, length: int, colored: list[int], certificates: list[str],
    rows: list[tuple[int, ...]],
) -> str:
    lines = module_header("Order67NineHighCutCatalog")
    lines.append("private def coloredRecords : List (Nat × Array Nat × NineHighAtlasCertificate) := [")
    lines.extend(
        f"  ({i}, {render_row(rows[i])}, {certificates[i].strip().removesuffix(',')}),"
        for i in colored[start : start + length]
    )
    lines.extend(
        [
            "]",
            "",
            f"def nineHighColoredRows{group:02d} : List (Nat × Array Nat) :=",
            "  coloredRecords.map (fun record => (record.1, record.2.1))",
            "",
            f"theorem nine_high_colored_keys_{group} :",
            f"    nineHighColoredRows{group:02d}.map Prod.fst = (nineHighColoredIndices.drop {start}).take {length} := by",
            "  decide +kernel",
            "",
            "private def coloredRecordCheck (record : Nat × Array Nat × NineHighAtlasCertificate) : Bool :=",
            "  record.2.2.check record.2.1",
            "",
            "private theorem coloredRecordsChecked :",
            "    coloredRecords.all coloredRecordCheck = true := by",
            "  decide +kernel",
            "",
            f"theorem nine_high_colored_group_{group} (p : Nat × Array Nat)",
            f"    (hp : p ∈ nineHighColoredRows{group:02d}) (c : Fin 9 → Nat) :",
            "    ¬ NineHighProjectedProfile (atlasGraphOfRows p.2) c := by",
            f"  unfold nineHighColoredRows{group:02d} at hp",
            "  obtain ⟨record, hMem, hEq⟩ := List.mem_map.mp hp",
            "  rw [← hEq]",
            "  have hCheck := List.all_eq_true.mp coloredRecordsChecked record hMem",
            "  exact nine_high_atlas_certificate_sound hCheck c",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def render_colored_merge(colored_groups: list[tuple[int, int]]) -> str:
    lines = [
        "/- Generated by Order67NineHighCutCheck.py. -/",
        "import Order67TriangleFreeAtlasNineLevel9",
        *(f"import Order67NineHighCutColored{group:02d}" for group in range(len(colored_groups))),
        "",
        "namespace Erdos151.Order67",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 0",
        "",
    ]
    for group in range(len(colored_groups)):
        lines.extend(
            [
                f"private theorem coloredAligned{group} :",
                f"    nineHighColoredRows{group:02d}.all (fun p => decide (p.2 = atlasLevel9RowAt p.1)) = true := by",
                "  decide +kernel",
                "",
            ]
        )
    chunks = [f"((nineHighColoredIndices.drop {first}).take {length})" for first, length in colored_groups]
    lines.append("private theorem coloredCover :")
    lines.extend(f"    {chunk} ++ (" for chunk in chunks[:-1])
    lines.extend(
        [
            f"    {chunks[-1]}{')' * (len(chunks) - 1)} = nineHighColoredIndices := by decide +kernel",
            "",
            "theorem nine_high_colored_checked (i : Nat) (c : Fin 9 → Nat)",
            "    (hi : i ∈ nineHighColoredIndices) :",
            "    ¬ NineHighProjectedProfile (atlasGraphOfRows (atlasLevel9RowAt i)) c := by",
            "  rw [← coloredCover] at hi",
        ]
    )
    for group in range(len(chunks)):
        final = group == len(chunks) - 1
        h_member = "hi" if final else f"h{group}"
        lead = "  " if final else "  · "
        indent = "  " if final else "    "
        if not final:
            lines.append(f"  rcases List.mem_append.mp hi with {h_member} | hi")
        lines.extend(
            [
                f"{lead}rw [← nine_high_colored_keys_{group}] at {h_member}",
                f"{indent}obtain ⟨p, hp, hIndex⟩ := List.mem_map.mp {h_member}",
                f"{indent}have hRow := of_decide_eq_true (List.all_eq_true.mp coloredAligned{group} p hp)",
                f"{indent}simpa only [← hIndex, ← hRow] using nine_high_colored_group_{group} p hp c",
            ]
        )
    lines.extend(["", "end Erdos151.Order67", ""])
    return "\n".join(lines)


def render_alignment(group: int, first: int, stop: int) -> str:
    width = stop - first
    lines = module_header("Order67TriangleFreeAtlasNineLevel9")
    lines.insert(2, f"import Order67NineHighCutRows{group:02d}")
    lines.extend(
        [
            "private theorem localRowsAligned :",
            f"    ∀ j : Fin {width}, nineHighRowsAt{group:02d} j.val = atlasLevel9RowAt ({first} + j.val) := by",
            "  decide +kernel",
            "",
            f"theorem nine_high_aligned_group_{group} (i : Nat) (hLo : {first} ≤ i) (hHi : i < {stop}) :",
            f"    nineHighRowsAt{group:02d} (i - {first}) = atlasLevel9RowAt i := by",
            f"  have h := localRowsAligned ⟨i - {first}, by omega⟩",
            f"  change nineHighRowsAt{group:02d} (i - {first}) = atlasLevel9RowAt ({first} + (i - {first})) at h",
            "  simpa only [Nat.add_sub_of_le hLo] using h",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def render_aggregate(groups: list[tuple[int, int]]) -> str:
    lines = [
        "/- Generated by Order67NineHighCutCheck.py. -/",
        "import Order67NineHighCutColored",
        *(f"import Order67NineHighCutAlign{group:02d}" for group in range(len(groups))),
        "",
        "namespace Erdos151.Order67",
        "",
        "/-- Every checked nine-vertex atlas row excludes the projected conditions. -/",
        "theorem nine_high_atlas_projected_profile_impossible (i : Fin 1897) (c : Fin 9 → Nat) :",
        "    ¬ NineHighProjectedProfile (atlasGraphOfRows (atlasLevel9Rows[i.val]?.getD #[])) c := by",
        "  have hi : i.val < 1897 := i.isLt",
        "  rw [← atlasLevel9RowAt_eq_lookup i.val hi]",
    ]
    for group, (_, stop) in enumerate(groups[:-1]):
        lines.extend(
            [
                f"  by_cases h{group} : i.val < {stop}",
                f"  · exact nine_high_direct_group_{group} i.val (by omega) h{group} _",
                f"      (nine_high_aligned_group_{group} i.val (by omega) h{group}) c",
                "      (nine_high_colored_checked i.val c)",
            ]
        )
    lines.extend(
        [
            f"  exact nine_high_direct_group_{len(groups) - 1} i.val (by omega) hi _",
            f"    (nine_high_aligned_group_{len(groups) - 1} i.val (by omega) hi) c",
            "    (nine_high_colored_checked i.val c)",
            "",
            "#print axioms nine_high_atlas_projected_profile_impossible",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def generated_modules(
    certificates: list[str], colored: list[int], rows: list[tuple[int, ...]]
) -> dict[str, str]:
    groups = [(0, DIRECT_FIRST_GROUP_SIZE)]
    groups.extend(
        (start, min(start + DIRECT_GROUP_SIZE, ATLAS_SIZE))
        for start in range(DIRECT_FIRST_GROUP_SIZE, ATLAS_SIZE, DIRECT_GROUP_SIZE)
    )
    colored_set = set(colored)
    modules = {"Order67NineHighCutCatalog.lean": render_catalog(colored)}
    modules.update(
        {
            f"Order67NineHighCutRows{group:02d}.lean": render_direct_group(
                group, first, stop, certificates, colored_set, rows
            )
            for group, (first, stop) in enumerate(groups)
        }
    )
    modules.update(
        {
            f"Order67NineHighCutAlign{group:02d}.lean": render_alignment(group, first, stop)
            for group, (first, stop) in enumerate(groups)
        }
    )
    colored_groups = [(0, min(COLORED_FIRST_GROUP_SIZE, len(colored)))]
    colored_groups.extend(
        (start, min(COLORED_GROUP_SIZE, len(colored) - start))
        for start in range(COLORED_FIRST_GROUP_SIZE, len(colored), COLORED_GROUP_SIZE)
    )
    modules.update(
        {
            f"Order67NineHighCutColored{group:02d}.lean": render_colored_group(
                group, first, length, colored, certificates, rows
            )
            for group, (first, length) in enumerate(colored_groups)
        }
    )
    modules["Order67NineHighCutColored.lean"] = render_colored_merge(colored_groups)
    modules["Order67NineHighCut.lean"] = render_aggregate(groups)
    return modules


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--emit", action="store_true", help="print the generated Lean table")
    choice.add_argument("--emit-pilot", action="store_true", help="print a kernel-check calibration module")
    choice.add_argument("--write-shards", action="store_true", help="write the generated Lean row modules")
    choice.add_argument("--check", action="store_true", help="compare the generated Lean row modules")
    choice.add_argument("--list-modules", action="store_true", help="list generated Lean modules in build order")
    args = parser.parse_args()
    certificates, colored, categories, total_leaves = build_certificates()
    rows = read_atlas()
    if args.emit_pilot:
        sys.stdout.buffer.write(render_pilot(certificates, colored, rows).encode("utf-8"))
    elif args.list_modules:
        print("\n".join(generated_modules(certificates, colored, rows)))
    elif args.emit:
        lines = [
            "def nineHighAtlasCertificates : Array NineHighAtlasCertificate := #[",
            *certificates,
            "]",
            "",
            "def nineHighColoredIndices : List Nat := [" + ", ".join(map(str, colored)) + "]",
            "",
        ]
        sys.stdout.buffer.write("\n".join(lines).encode("utf-8"))
    else:
        if args.write_shards or args.check:
            for filename, text in generated_modules(certificates, colored, rows).items():
                path = ATLAS.with_name(filename)
                if args.write_shards:
                    path.write_text(text, encoding="utf-8", newline="\n")
                elif path.read_text(encoding="utf-8") != text:
                    raise SystemExit(f"generated module differs: {filename}")
        print(f"Checked-by-generator atlas records: {len(certificates)}")
        print(f"Certificate record kinds: {dict(categories)}")
        print(f"Colored tree leaves: {total_leaves}")


if __name__ == "__main__":
    main()
