"""Generate the segmented 12/27 graph lifts and their lightweight literal checks."""

from collections import defaultdict
import argparse
import json
from pathlib import Path
from shutil import copyfile
import re

from Order67PackingCheck import graph6_neighbors
from Order67ResidualTwelveExactAtlasTwentySevenCertificates import entries
from Order67ResidualRootCertificates import ATLAS


PREFIX = "Order67ResidualTwelveExactAtlasTwentySeven"
NS = "Erdos151.Order67.ResidualTwelveTwentySeven."


def write(output, name, content):
    (output / f"{name}.lean").write_text(content, encoding="utf-8", newline="\n")


def prepare(output, original, receipt, levels, grouping):
    code_ids = {
        code: index for index, (code, _) in enumerate(sorted(receipt["targets"]))
    }
    catalogue = ",\n".join(
        f"  #{graph6_neighbors(code.encode('ascii'), 12, 27)}" for code in code_ids
    )
    targets = f"""import {PREFIX}IsoCheck

/-! Literal adjacency rows for the 177 exterior labels. -/
namespace {NS}IsoTargets

def rows : List (Array Nat) := [
{catalogue}
]

end {NS}IsoTargets
"""
    write(output, f"{PREFIX}IsoTargetData", targets)
    profiles = defaultdict(dict)
    for d, si, ni, widths, records in receipt["cases"]:
        profiles[d, si, ni][tuple(widths)] = records
    batches = defaultdict(list)
    for group in grouping:
        batches[group["batch"]].append((group["degree"], group["far"], group["near"]))
    build_order = []
    for batch, groups in sorted(batches.items()):
        if groups[0][0] == 3:
            build_order.extend(split_degree_three(output, original, batch))
            continue
        build_order.append(f"{PREFIX}GraphBatch{batch:02}")
        group_proofs = []
        for d, si, ni in groups:
            s = 11 - d
            outside, near = levels[s][si], levels[d][ni]
            _, _, witnesses, _ = entries(
                s, d, outside, near, profiles[d, si, ni], code_ids
            )
            stem = f"S{si}N{ni}"
            name = "Iso" + stem
            numeric = "Kernel" + stem
            formatted = ",\n".join(
                f" ⟨{list(masks)}, {target}, #{image}⟩"
                for masks, target, image in witnesses
            )
            group_proofs.append(f"""namespace {NS}{name}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
{formatted}
]

theorem checked :
    rows.all (isoCheck {s} {d} {numeric}.outside {numeric}.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck {s} {numeric}.outside {numeric}.options = true := by decide +kernel

theorem masks : {numeric}.witnessMasks = rows.map (·.masks) := by decide +kernel

end {NS}{name}
""")
        facts = f"{PREFIX}IsoFacts{batch:02}"
        imports = (
            f"import {PREFIX}IsoTargetData\nimport {PREFIX}KernelBatch{batch:02}\n\n"
        )
        write(
            output,
            facts,
            imports
            + "/-! Lightweight closed certificate facts for the graph lift. -/\n\n"
            + "\n".join(group_proofs),
        )
        graph_stem = f"{PREFIX}GraphBatch{batch:02}"
        old = (original / f"{graph_stem}.lean").read_text(encoding="utf-8")
        transformed = f"import {facts}\nimport {PREFIX}IsoSound\n" + old
        for d, si, ni in groups:
            s = 11 - d
            stem = f"S{si}N{ni}"
            numeric, facts_name = "Kernel" + stem, "Iso" + stem
            start = transformed.index(f"namespace {NS}{stem}\n")
            end = transformed.index(f"end {NS}{stem}\n", start)
            stanza = transformed[start:end]
            stanza = re.sub(
                r"private theorem optionsChecked .*?\n\n",
                f"""private theorem optionsChecked :
    ResidualRootWidthOptionsValid {s} outside {numeric}.options := width_options_check_sound {facts_name}.widths

""",
                stanza,
                flags=re.DOTALL,
            )
            witness_start = stanza.index("private def witnesses0 :")
            witness_end = stanza.index("private theorem width", witness_start)
            stanza = (
                stanza[:witness_start]
                + f"""private def witnesses : Array (ResidualTwelveAtlasRow {s} {d}) :=
  {facts_name}.rows.map (IsoWitness.toAtlasRow {s} {d})

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck {s} {d} outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound {facts_name}.checked

private theorem witnessMasks_eq : {numeric}.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using {facts_name}.masks

"""
                + stanza[witness_end:]
            )
            stanza = stanza.replace(
                "    rw [witnessMasks_eq] <;> rfl", "    rw [witnessMasks_eq]"
            )
            transformed = transformed[:start] + stanza + transformed[end:]
        write(output, graph_stem, transformed)
    (output / "GRAPH_ORDER.txt").write_text(
        "\n".join(build_order) + "\n", encoding="utf-8", newline="\n"
    )
    for suffix in ("Degree3", "Degree4", ""):
        filename = f"{PREFIX}{suffix}.lean"
        copyfile(original / filename, output / filename)


def split_degree_three(output, original, batch):
    """Replay the smaller degree-three case in independent side-pair namespaces."""
    name = f"{PREFIX}GraphBatch{batch:02}"
    text = (original / f"{name}.lean").read_text(encoding="utf-8")
    imports = "\n".join(
        line for line in text.splitlines() if line.startswith("import ")
    )
    groups = re.findall(
        rf"^namespace {re.escape(NS)}(S\d+N\d+)\n(.*?)^end {re.escape(NS)}\1\n",
        text,
        re.MULTILINE | re.DOTALL,
    )
    if not groups:
        raise ValueError(f"No rooted graph groups in {name}.")
    modules = []
    for group, body in groups:
        module = f"{PREFIX}Graph{group}"
        body = body.replace(
            "    rw [witnessMasks_eq] <;> rfl", "    rw [witnessMasks_eq]"
        )
        body = body.replace(
            "  simp only [witnesses, Array.all_append, witnesses0Checked, Bool.true_and]",
            "  simpa only [witnesses] using witnesses0Checked",
        )
        header = (
            imports + "\n\n/-! Lift one side-pair's exact-width certificates. -/\n\n"
        )
        write(
            output, module, header + f"namespace {NS}{group}\n{body}end {NS}{group}\n"
        )
        modules.append(module)
    wrapper = "".join(f"import {module}\n" for module in modules)
    write(output, name, wrapper + "\n/-! Combine the checked side-pair lifts. -/\n")
    return [*modules, name]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--source", type=Path, required=True, help="Output of the rooted cut generator"
    )
    parser.add_argument(
        "--evidence", type=Path, required=True, help="Rooted cut census"
    )
    parser.add_argument(
        "--groups",
        type=Path,
        required=True,
        help="Rooted cut generator's JSONL summary",
    )
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    levels = json.loads(ATLAS.read_bytes())["levels"]
    receipt = json.loads(args.evidence.read_bytes())
    grouping = [
        json.loads(line)
        for line in args.groups.read_text(encoding="utf-8-sig").splitlines()
    ]
    if len(grouping) != 32:
        raise ValueError("Expected 32 side-label pairs in the supplied group manifest.")
    prepare(args.output, args.source, receipt, levels, grouping)


if __name__ == "__main__":
    main()
