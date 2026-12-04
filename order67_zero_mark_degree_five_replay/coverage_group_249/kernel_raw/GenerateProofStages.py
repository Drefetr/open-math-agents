"""Emit independent kernel proof stages for the archived topology-249 raw profiles."""

import argparse
import json
from pathlib import Path


ARCHIVE = Path("order67_zero_mark_degree_five_replay/coverage_group_249/raw-cases.json")

STEP_LEMMAS = """
private theorem label_eq {L U : DegreeSixLabel} (hMask : L.mask = U.mask)
    (hSpokes : L.spokes = U.spokes) : L = U := by
  cases L
  cases U
  simp_all

private theorem cut_step {U V : DegreeSixLabel} {x : Fin 14} {xs : List (Fin 14)}
    (hNext : lowerSpokeCap U x = V)
    (hGrade : 9 ≤ packedGrade U x ∧ 0 < U.spokes x)
    (hLocal : packedGradeRawCheck U x (packedGrade U x) = true)
    (hTail : spokeRawCutsCheck V xs = true) : spokeRawCutsCheck U (x :: xs) = true := by
  rw [spokeRawCutsCheck, hNext, hLocal, hTail, decide_eq_true hGrade]
  rfl
"""


def write_module(directory, module, lines):
    path = directory / f"{module}.lean"
    source = "\n".join(lines).strip() + "\n"
    if not path.exists() or path.read_text(encoding="utf-8") != source:
        path.write_text(source, encoding="utf-8", newline="\n")
    return module


def generate(directory, index, record):
    masks = record["adjacency_masks"]
    cuts = record["cuts"]
    profiles = [record["initial_spoke_caps"]]
    grades = []
    for x in cuts:
        profile = profiles[-1].copy()
        grades.append(masks[x].bit_count() + profile[x])
        assert profile[x] > 0 and grades[-1] >= 9
        profile[x] -= 1
        profiles.append(profile)
    name = f"Group249RawCase{index}"
    common = [
        "open Erdos151.Order67",
        f"namespace {name}",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 0",
        "",
    ]
    profile_module = name + "Profiles"
    header = [
        "import Order67SpokeRawCuts",
        "import Order67RootCoverageGroup249RawData",
        "",
        "/-! Literal optimistic profiles for the staged raw replay. -/",
        "",
        *common,
    ]
    for step, profile in enumerate(profiles):
        mask = f"#{masks}[i.val]?.getD 0" if step == 0 else "p0.mask"
        lhs = "mask i" if step == 0 else "mask"
        header.extend(
            [
                f"def p{step} : DegreeSixLabel where",
                f"  {lhs} := {mask}",
                f"  spokes i := #{profile}[i.val]?.getD 0",
                "",
            ]
        )
    modules = [write_module(directory, profile_module, [*header, f"end {name}"])]
    stages = []
    for step in range(len(profiles)):
        statement = (
            f"packedGradeRawCheck p{step} {cuts[step]} {grades[step]}"
            if step < len(cuts)
            else f"packedGlobalRawCheck p{step}"
        )
        stages.append(
            write_module(
                directory,
                f"{name}Stage{step}",
                [
                    f"import {profile_module}",
                    "",
                    "/-! Kernel replay of one raw budget. -/",
                    "",
                    *common,
                    f"theorem stage{step} : {statement} = true := by decide +kernel",
                    "",
                    f"end {name}",
                ],
            )
        )
    combine = [
        *(f"import {stage}" for stage in stages),
        "",
        "/-! Compose the kernel checks at the archived raw case. -/",
        "",
        *common,
        STEP_LEMMAS,
    ]
    for step, x in enumerate(cuts):
        proof = f"""private theorem next{step} : lowerSpokeCap p{step} {x} = p{step + 1} :=
  label_eq rfl (funext (show ∀ i : Fin 14,
    (lowerSpokeCap p{step} {x}).spokes i = p{step + 1}.spokes i by decide +kernel))"""
        combine.extend([proof, ""])
    combine.extend(
        [
            f"theorem checked : spokeRawCutsCheck (group249RawLabel {index}) (group249RawCuts {index}) = true := by",
            f"  change spokeRawCutsCheck p0 {cuts} = true",
        ]
    )
    indent = "  "
    for step, x in enumerate(cuts):
        combine.extend(
            [
                f"{indent}refine cut_step next{step} (by decide +kernel) ?_ ?_",
                f"{indent}· rw [show packedGrade p{step} {x} = {grades[step]} by decide +kernel]",
                f"{indent}  exact stage{step}",
            ]
        )
        if step + 1 < len(cuts):
            combine.append(f"{indent}·")
        else:
            combine.append(f"{indent}· exact stage{step + 1}")
        indent += "  "
    combine.extend(["", "#print axioms checked", "", f"end {name}"])
    return [*modules, *stages, write_module(directory, name, combine)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("cases", type=int, nargs="+")
    args = parser.parse_args()
    catalog = json.loads(ARCHIVE.read_text(encoding="utf-8"))["records"]
    args.directory.mkdir(parents=True, exist_ok=True)
    for index in args.cases:
        if not 0 <= index < len(catalog):
            raise ValueError(f"Unknown topology-249 case {index}")
        print(*generate(args.directory, index, catalog[index]), sep="\n")


if __name__ == "__main__":
    main()
