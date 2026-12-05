"""Build the untrusted eight-high witness table checked by Lean."""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from pathlib import Path


VERTICES = tuple(range(8))
ATLAS = Path(__file__).with_name("Order67TriangleFreeAtlasEightLevel8.lean")
CORE = Path(__file__).with_name("Order67EightHighCutCore.lean")
BEGIN = "-- BEGIN GENERATED EIGHT-HIGH CERTIFICATES"
END = "-- END GENERATED EIGHT-HIGH CERTIFICATES"
BLOCK_SIZE = 8
GROUP_SIZE = 64
COLOR_GROUP_SIZE = 6


@dataclass(frozen=True)
class Support:
    mask: int
    vertices: tuple[int, ...]
    contacts: tuple[int, ...]
    fixed_effective: int
    fixed_raw: int

    @property
    def width(self) -> int:
        return len(self.vertices)

    def effective(self, spokes: tuple[int, ...]) -> int:
        return self.fixed_effective + sum(spokes[v] for v in self.vertices)

    def retains(self, center: int, degree: int, spokes: tuple[int, ...]) -> bool:
        contacts = self.contacts[center]
        lows = max(0, 5 - contacts)
        if (
            degree - contacts > 2
            or self.width - contacts > 4
            or lows > min(spokes[center], 9 - self.width)
        ):
            return False
        raw = self.fixed_raw + sum(spokes[v] for v in self.vertices)
        return (
            raw >= 52 + max(0, contacts + lows - 2)
            and self.effective(spokes) + 2 >= 52 + lows + min(2, contacts)
        )


@dataclass(frozen=True)
class Leaf:
    kind: str
    vertices: tuple[int, ...]


@dataclass(frozen=True)
class Split:
    vertex: int
    lower: Leaf | Split
    upper: Leaf | Split


def read_atlas() -> list[tuple[int, ...]]:
    rows = [
        tuple(int(n) for n in row.split(","))
        for row in re.findall(r"#\[(\d+(?:,\s+\d+){7})\]", ATLAS.read_text(encoding="utf-8"))
    ]
    if len(rows) != 410:
        raise ValueError(f"expected 410 atlas rows, got {len(rows)}")
    for row in rows:
        for v, neighbors in enumerate(row):
            reverse = sum(((row[w] >> v) & 1) << w for w in VERTICES)
            if neighbors != reverse or neighbors & (1 << v):
                raise ValueError(f"not a simple-graph row: {row}")
    return rows


def supports(row: tuple[int, ...], degrees: tuple[int, ...]) -> tuple[Support, ...]:
    result = []
    for mask in range(256):
        vertices = tuple(v for v in VERTICES if mask & (1 << v))
        if len(vertices) < 4 or any(row[v] & mask for v in vertices):
            continue
        contacts = tuple((neighbors & mask).bit_count() for neighbors in row)
        low_capacity = 5 * (9 - len(vertices))
        result.append(
            Support(
                mask,
                vertices,
                contacts,
                low_capacity
                + sum(min(2, contacts[v]) for v in VERTICES if not mask & (1 << v)),
                low_capacity + sum(degrees[v] for v in vertices),
            )
        )
    return tuple(result)


def avoids(menu: tuple[Support, ...], *vertices: int) -> bool:
    forbidden = sum(1 << v for v in set(vertices))
    return any(not support.mask & forbidden for support in menu)


def optimistic_failure(
    row: tuple[int, ...], degrees: tuple[int, ...], menu: tuple[Support, ...]
) -> tuple[int, int] | None:
    for v in VERTICES:
        if not avoids(menu, v):
            return v, v
    for v, w in combinations(VERTICES, 2):
        if not row[v] & (1 << w) and min(degrees[v], degrees[w]) <= 3:
            if not avoids(menu, v, w):
                return v, w
    return None


def avoidance_failure(
    row: tuple[int, ...], lower: tuple[int, ...], menu: tuple[Support, ...]
) -> Leaf | None:
    for v in VERTICES:
        if not avoids(menu, v):
            return Leaf("single", (v,))
    for v, w in combinations(VERTICES, 2):
        nonedge_case = not row[v] & (1 << w) and max(lower[v], lower[w]) >= 3
        if nonedge_case or lower[v] == lower[w] == 6:
            if not avoids(menu, v, w):
                return Leaf("pair", (v, w))
    return None


def retention_failure(
    degrees: tuple[int, ...], lower: tuple[int, ...], upper: tuple[int, ...],
    menu: tuple[Support, ...],
) -> Leaf | None:
    for v in VERTICES:
        if lower[v] + degrees[v] < 7:
            continue
        if not any(not s.mask & (1 << v) and s.retains(v, degrees[v], upper) for s in menu):
            return Leaf("retain", (v,))
    return None


def build_tree(
    row: tuple[int, ...], degrees: tuple[int, ...], menu: tuple[Support, ...],
    lower: tuple[int, ...], upper: tuple[int, ...],
) -> Leaf | Split:
    @cache
    def search(lo: tuple[int, ...], hi: tuple[int, ...]) -> tuple[int, Leaf | Split]:
        candidates = tuple(s for s in menu if s.effective(hi) >= 52)
        failure = avoidance_failure(row, lo, candidates) or retention_failure(
            degrees, lo, hi, candidates
        )
        if failure is not None:
            return 1, failure
        best: tuple[int, Leaf | Split] | None = None
        for v in VERTICES:
            if lo[v] == hi[v]:
                continue
            lower_count, lower_tree = search(lo, hi[:v] + (lo[v],) + hi[v + 1 :])
            upper_count, upper_tree = search(lo[:v] + (hi[v],) + lo[v + 1 :], hi)
            option = lower_count + upper_count, Split(v, lower_tree, upper_tree)
            if best is None or option[0] < best[0]:
                best = option
        if best is None:
            raise ValueError(f"unexcluded graph and spokes: {row}, {lo}")
        return best

    return search(lower, upper)[1]


def leaves(tree: Leaf | Split) -> int:
    if isinstance(tree, Leaf):
        return 1
    return leaves(tree.lower) + leaves(tree.upper)


def render_tree(tree: Leaf | Split, indent: str) -> str:
    if isinstance(tree, Leaf):
        return "." + tree.kind + " " + " ".join(str(v) for v in tree.vertices)
    return (
        f".split {tree.vertex}\n{indent}({render_tree(tree.lower, indent + '  ')})"
        f"\n{indent}({render_tree(tree.upper, indent + '  ')})"
    )


def build_certificates() -> tuple[str, tuple[int, ...], int, int]:
    lines = [BEGIN, "private def eightHighAtlasCertificates : Array EightHighAtlasCertificate := #["]
    survivors = []
    colored_survivors = 0
    total_leaves = 0
    for i, row in enumerate(read_atlas()):
        degrees = tuple(n.bit_count() for n in row)
        upper = tuple(min(6, 7 - d) for d in degrees)
        lower = tuple(max(0, 6 - d) for d in degrees)
        menu = tuple(s for s in supports(row, degrees) if s.effective(upper) >= 52)
        failure = optimistic_failure(row, degrees, menu)
        if failure is not None:
            v, w = failure
            lines.append(f"  .direct {v} {w},")
            continue
        survivors.append(i)
        for color in product(*(range(lo, hi + 1) for lo, hi in zip(lower, upper, strict=True))):
            candidates = tuple(s for s in menu if s.effective(color) >= 52)
            if avoidance_failure(row, color, candidates) is None:
                colored_survivors += 1
                if retention_failure(degrees, color, color, candidates) is None:
                    raise ValueError(f"unexcluded atlas index {i}, spokes {color}")
        tree = build_tree(row, degrees, menu, lower, upper)
        total_leaves += leaves(tree)
        masks = ", ".join(str(s.mask) for s in menu)
        lines.append(f"  .colored [{masks}]\n    ({render_tree(tree, '      ')}),")
    colored_indices = ", ".join(str(i) for i in survivors)
    lines.extend(["]", "", f"def eightHighColoredIndices : List Nat := [{colored_indices}]", END])
    return "\n".join(lines), tuple(survivors), colored_survivors, total_leaves


def render_direct_group(group: int, first: int, stop: int) -> str:
    bounds = [(start, min(BLOCK_SIZE, stop - start)) for start in range(first, stop, BLOCK_SIZE)]
    lines = [
        "/- Generated by Order67EightHighCutCheck.py. -/",
        "import Order67EightHighCutCore",
        "",
        "namespace Erdos151.Order67",
        "",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 0",
        "",
    ]
    for block, (start, length) in enumerate(bounds):
        lines.extend(
            [
                f"private theorem eightHighBlock{block} :",
                f"    ∀ j : Fin {length}, eightHighDirectCheckRow ({start} + j.val) = true := by",
                "  decide +kernel",
                "",
            ]
        )
    lines.extend(
        [
            f"theorem eight_high_direct_group_{group} (i : Nat) (hLo : {first} ≤ i) (hHi : i < {stop}) :",
            "    eightHighDirectCheckRow i = true := by",
        ]
    )
    for block, (start, length) in enumerate(bounds[:-1]):
        lines.append(f"  by_cases h{block} : i < {start + length}")
        lines.append(f"  · exact eight_high_direct_check_of_block eightHighBlock{block} (by omega) (by omega)")
    lines.extend(
        [
            f"  exact eight_high_direct_check_of_block eightHighBlock{len(bounds) - 1} (by omega) (by omega)",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def render_colored_group(group: int, first: int, length: int) -> str:
    return "\n".join(
        [
            "/- Generated by Order67EightHighCutCheck.py. -/",
            "import Order67EightHighCutCore",
            "",
            "namespace Erdos151.Order67",
            "",
            "set_option maxRecDepth 20000",
            "set_option maxHeartbeats 0",
            "",
            f"theorem eightHighColoredCheckGroup{group} :",
            f"    ((eightHighColoredIndices.drop {first}).take {length}).all eightHighCheckRow = true := by",
            "  decide +kernel",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )


def render_colored(groups: list[tuple[int, int]]) -> str:
    lines = [
        "/- Generated by Order67EightHighCutCheck.py. -/",
        *(f"import Order67EightHighCutColored{group:02d}" for group in range(len(groups))),
        "",
        "namespace Erdos151.Order67",
        "",
        "private theorem eightHighColoredCover :",
    ]
    chunks = [f"((eightHighColoredIndices.drop {first}).take {length})" for first, length in groups]
    lines.extend(f"    {chunk} ++" for chunk in chunks[:-1])
    lines.extend(
        [
            f"    {chunks[-1]} = eightHighColoredIndices := by",
            "  decide +kernel",
            "",
            "private theorem eightHighColoredChecks :",
            "    eightHighColoredIndices.all eightHighCheckRow = true := by",
            "  rw [← eightHighColoredCover]",
            "  simp only [List.all_append, Bool.and_eq_true, and_assoc]",
            "  exact ⟨" + ", ".join(f"eightHighColoredCheckGroup{group}" for group in range(len(groups))) + "⟩",
            "",
            "theorem eight_high_colored_checked (i : Nat) (hi : i ∈ eightHighColoredIndices) :",
            "    eightHighCheckRow i = true :=",
            "  List.all_eq_true.mp eightHighColoredChecks i hi",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def render_aggregate(groups: list[tuple[int, int]]) -> str:
    lines = [
        "/- Generated by Order67EightHighCutCheck.py. -/",
        "import Order67EightHighCutColored",
        *(f"import Order67EightHighCutRows{group:02d}" for group in range(len(groups))),
        "",
        "namespace Erdos151.Order67",
        "",
        "private theorem eightHighDirectChecked (i : Fin 410) : eightHighDirectCheckRow i.val = true := by",
    ]
    for group, (_, stop) in enumerate(groups[:-1]):
        lines.append(f"  by_cases h{group} : i.val < {stop}")
        lines.append(f"  · exact eight_high_direct_group_{group} i.val (by omega) (by omega)")
    lines.extend(
        [
            f"  exact eight_high_direct_group_{len(groups) - 1} i.val (by omega) (by omega)",
            "",
            "/-- Every checked eight-vertex atlas representative defeats projected avoidance",
            "or the grade-seven retained-neighborhood test. -/",
            "theorem eight_high_atlas_projected_profile_impossible (i : Fin 410) (c : Fin 8 → Nat) :",
            "    ¬ EightHighProjectedProfile (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])) c :=",
            "  eight_high_atlas_row_sound i c (eightHighDirectChecked i) eight_high_colored_checked",
            "",
            "#print axioms eight_high_atlas_projected_profile_impossible",
            "",
            "end Erdos151.Order67",
            "",
        ]
    )
    return "\n".join(lines)


def generated_modules(colored_count: int) -> dict[str, str]:
    groups = [(start, min(start + GROUP_SIZE, 410)) for start in range(0, 410, GROUP_SIZE)]
    modules = {
        f"Order67EightHighCutRows{group:02d}.lean": render_direct_group(group, first, stop)
        for group, (first, stop) in enumerate(groups)
    }
    colored_groups = [
        (first, min(COLOR_GROUP_SIZE, colored_count - first))
        for first in range(0, colored_count, COLOR_GROUP_SIZE)
    ]
    modules.update(
        {
            f"Order67EightHighCutColored{group:02d}.lean": render_colored_group(group, first, length)
            for group, (first, length) in enumerate(colored_groups)
        }
    )
    modules["Order67EightHighCutColored.lean"] = render_colored(colored_groups)
    modules["Order67EightHighCut.lean"] = render_aggregate(groups)
    return modules


def update_generated_sources(table: str, colored_count: int, write: bool) -> None:
    core = CORE.read_text(encoding="utf-8")
    start = core.index(BEGIN)
    stop = core.index(END, start) + len(END)
    if write:
        CORE.write_text(core[:start] + table + core[stop:], encoding="utf-8", newline="\n")
    elif core[start:stop] != table:
        raise SystemExit("generated certificate table differs from Lean core")
    for filename, expected in generated_modules(colored_count).items():
        path = CORE.with_name(filename)
        if write:
            path.write_text(expected, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != expected:
            raise SystemExit(f"generated module differs: {filename}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--emit", action="store_true", help="print the generated Lean table")
    choice.add_argument("--write-shards", action="store_true", help="regenerate the Lean table and row modules")
    choice.add_argument("--check", action="store_true", help="compare the generated Lean table and row modules")
    args = parser.parse_args()
    table, survivors, colored, total_leaves = build_certificates()
    if args.emit:
        sys.stdout.buffer.write((table + "\n").encode("utf-8"))
    else:
        if args.check or args.write_shards:
            update_generated_sources(table, len(survivors), args.write_shards)
        print(f"Optimistic survivors ({len(survivors)}): {', '.join(map(str, survivors))}")
        print(f"Colored survivors before retention: {colored}")
        print("Colored survivors after retention: 0")
        print(f"Leaves in the colored certificate trees: {total_leaves}")


if __name__ == "__main__":
    main()
