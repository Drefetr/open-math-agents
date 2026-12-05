"""Emit finite extension checks for a triangle-free twelve-set at order seventeen."""

import argparse
from itertools import combinations
from pathlib import Path

from Order67PackingCheck import graph6_neighbors
from Order67ResidualRootCertificates import has_edge
from Order67TriangleFreeTwelveLowAtlasCertificates import chunks, header, nat_list, write_module, write_plan


PREFIX = "Order67FourFiveSeventeenTriangleFreeTwelve"
FOUR_CONTACTS = (4, 4, 4, 4, 4)


def first_domain():
    far = graph6_neighbors(b"KoCIHaO@XDHB", 12, 20)
    independent_fours = [sum(1 << i for i in group) for group in combinations(range(12), 4)
                         if all(not has_edge(far, u, v) for u, v in combinations(group, 2))]
    masks = []
    for group in combinations(range(12), 4):
        mask = sum(1 << i for i in group)
        if all(mask & independent for independent in independent_fours):
            masks.append(mask)
    return sorted(masks)


def emit_case(output, plan, near, index, widths, buckets):
    name = f"{PREFIX}E20N{near}W{index}"
    scope = f"SeventeenE20N{near}W{index}"
    text = header([f"{PREFIX}Search"], "Kernel replay of one exact five-row extension case.")
    text += f"""namespace {scope}

private abbrev near := atlasLevel5Rows[{near}]?.getD #[]
private abbrev widths : List Nat := {nat_list(widths)}
private abbrev buckets : List (List Nat) := {nat_list(nat_list(b) for b in buckets)}

private theorem coverage :
    residualRootOptionsBucketCoverage (seventeenTriangleFreeOutsideOptions triangleFreeTwelveRows20)
      widths (seventeenTriangleFreeOutsideSelected widths) buckets = true := by
  decide +kernel
"""
    for number, bucket in enumerate(buckets):
        text += f"""
private theorem bucket{number} :
    seventeenTriangleFreeOutsideBucket triangleFreeTwelveRows20 near widths {nat_list(bucket)} = false := by
  decide +kernel
"""
    text += """
theorem excluded : seventeenTriangleFreeOutsideSearch triangleFreeTwelveRows20 near widths = false := by
  apply residual_root_selected_rows_excluded_by_buckets (buckets := buckets) coverage
  intro bucket h
  simp only [buckets, List.mem_cons, List.not_mem_nil, or_false] at h
"""
    if len(buckets) > 1:
        text += "  rcases h with " + " | ".join("rfl" for _ in buckets) + "\n"
        text += "".join(f"  · exact bucket{number}\n" for number in range(len(buckets)))
    else:
        text += "  subst bucket\n  exact bucket0\n"
    text += f"\nend {scope}\nend Erdos151.Order67\n"
    return write_module(output, plan, name, text)


def emit_assembly(output, plan, modules):
    text = header(["Mathlib.Combinatorics.SimpleGraph.Finite", f"{PREFIX}Cases", *modules],
                  "All feasible cuts around the triangle-free twelve-set.")
    text += """open SimpleGraph

theorem seventeen_triangle_free_twelve_outside_excluded
    {far : Array Nat} (hFar : far ∈ triangleFreeTwelveLowGraphs) (i : Fin 14) (hi : i.val ∈ [1, 2, 3])
    {widths : List Nat}
    (hWidths : widths ∈ seventeenOutsideWidths (atlasGraphOfRows (n := 12) far).edgeFinset.card i.val)
    (hEdges : (atlasGraphOfRows (n := 12) far).edgeFinset.card +
      (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card + widths.sum ≤ 42) :
    seventeenTriangleFreeOutsideSearch far (atlasLevel5Rows[i.val]?.getD #[]) widths = false := by
  simp only [triangleFreeTwelveLowGraphs, List.mem_cons, List.not_mem_nil, or_false] at hFar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hFar with rfl | rfl | rfl <;> rcases hi with hi | hi | hi
"""
    for far, size, label in (("21A", 21, "a"), ("21B", 21, "b"), ("20", 20, None)):
        for near in (1, 2, 3):
            text += f"""  · have hi' : i = ⟨{near}, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows{far}).edgeFinset.card = {size} := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
"""
            if size == 21:
                text += "    subst widths\n"
                if near == 1:
                    text += f"    exact seventeen_triangle_free_outside21_{label}\n"
                else:
                    text += f"""    have hNearSize : (atlasGraphOfRows (n := 5) (atlasLevel5Rows[{near}]?.getD #[])).edgeFinset.card = 2 := by
      decide +kernel
    rw [hNearSize] at hEdges
    change 21 + 2 + 20 ≤ 42 at hEdges
    omega
"""
            elif near == 1:
                text += "    rcases hWidths with rfl | rfl | rfl | rfl | rfl | rfl\n"
                text += "".join(f"    · exact SeventeenE20N1W{j}.excluded\n" for j in range(6))
            else:
                text += f"    subst widths\n    exact SeventeenE20N{near}W0.excluded\n"
    text += "\nend Erdos151.Order67\n"
    write_module(output, plan, f"{PREFIX}CutCertificates", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bucket-size", type=int, default=4)
    args = parser.parse_args()
    if args.bucket_size < 1:
        parser.error("--bucket-size must be positive")
    domain = first_domain()
    if len(domain) != 16:
        raise ValueError("Unexpected first-row domain")
    buckets = chunks(domain, args.bucket_size)
    plan = []
    widths = [FOUR_CONTACTS] + [tuple(5 if i == j else 4 for i in range(5)) for j in range(5)]
    modules = [emit_case(args.output, plan, 1, i, w, buckets) for i, w in enumerate(widths)]
    modules += [emit_case(args.output, plan, near, 0, FOUR_CONTACTS, buckets) for near in (2, 3)]
    emit_assembly(args.output, plan, modules)
    manifest = [
        {"atlas_label": label, "near_index": 1, "widths": FOUR_CONTACTS, "method": "kernel evaluation"}
        for label in ("21A", "21B")
    ]
    manifest += [
        {"atlas_label": "20", "near_index": near, "widths": w, "module": module,
         "method": "bucketed kernel evaluation"}
        for (near, w), module in zip([(1, w) for w in widths] + [(2, FOUR_CONTACTS), (3, FOUR_CONTACTS)],
                                     modules, strict=True)
    ]
    manifest += [
        {"atlas_label": label, "near_index": near, "method": "edge budget"}
        for label in ("21A", "21B") for near in (2, 3)
    ]
    write_plan(args.output, plan, manifest, [
        "Order67FourFiveSeventeenTriangleFreeTwelveCertificates.py",
        "Order67FourFiveSeventeenTriangleFreeTwelveSearch.lean",
        "Order67FourFiveSeventeenTriangleFreeTwelveCases.lean",
        "Order67TriangleFreeTwelveLowAtlasCertificates.py",
        "Order67TriangleFreeTwelveLowAtlasData.lean",
        "Order67PackingCheck.py",
        "Order67ResidualRootCertificates.py",
        "Order67ResidualRootCut.lean",
        "Order67RootedCutPackedTables.lean",
        "Order67RootedCutLargeIndependent.lean",
    ], {"bucket_size": args.bucket_size})


if __name__ == "__main__":
    main()
