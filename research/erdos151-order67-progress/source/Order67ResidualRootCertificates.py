"""Emit the Lean certificates for the sparse rooted (4,4) atlas cuts."""

import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ATLAS = ROOT / "Order67TriangleFreeAtlasEightCertificate.json"
ROOT_CUTS = ((7, 4, 25), (8, 4, 32), (8, 5, 38), (8, 6, 46))
STRONGER_CUTS = ((8, 6, 47),)


def has_edge(rows, left, right):
    return bool(rows[left] & (1 << right))


def edge_count(rows):
    return sum(has_edge(rows, i, j) for i, j in combinations(range(len(rows)), 2))


def allowed_indices(level):
    """Keep the triangle-free atlas representatives with no independent four."""
    return [
        i for i, rows in enumerate(level)
        if not any(
            all(not has_edge(rows, x, y) for x, y in combinations(four, 2))
            for four in combinations(range(len(rows)), 4)
        )
    ]


def width_vectors(outside_size, neighbors, budget):
    size = len(neighbors)
    nonedges = [
        (i, j) for i, j in combinations(range(size), 2)
        if not has_edge(neighbors, i, j)
    ]
    domains = [
        range(size - 1 - row.bit_count(), outside_size + 1) for row in neighbors
    ]
    return [
        widths for widths in product(*domains)
        if sum(widths) <= budget
        and all(widths[i] + widths[j] >= outside_size - 3 for i, j in nonedges)
    ]


def selected_rows(outside_complement, neighbors, widths):
    labels = range(len(outside_complement))
    triangles = [
        sum(1 << i for i in triple) for triple in combinations(labels, 3)
        if all(not has_edge(outside_complement, a, b) for a, b in combinations(triple, 2))
    ]
    edges = [(1 << a) + (1 << b) for a, b in combinations(labels, 2)
             if not has_edge(outside_complement, a, b)]
    nonedges = [(1 << a) + (1 << b) for a, b in combinations(labels, 2)
                if has_edge(outside_complement, a, b)]
    options = [
        [mask for mask in range(1 << len(outside_complement))
         if mask.bit_count() == width and all(mask & t != t for t in triangles)]
        for width in widths
    ]

    @lru_cache(maxsize=None)
    def compatible(adjacent, left, right):
        if adjacent:
            return all((left & right) & edge != edge for edge in edges)
        return all((left | right) & edge for edge in nonedges)

    def extends(rows, domains):
        if not rows:
            return True
        i, *remaining = rows
        return any(
            extends(remaining, {
                j: [other for other in domains[j] if compatible(has_edge(neighbors, i, j), mask, other)]
                for j in remaining
            })
            for mask in domains[i]
        )

    for count in range(1, len(neighbors) + 1):
        for selection in combinations(range(len(neighbors)), count):
            order = sorted(selection, key=lambda i: (len(options[i]), i))
            if not extends(order, dict(enumerate(options))):
                return order
    raise ValueError(f"Unexpected feasible cut for width vector {widths}")


def emit_group(outside_size, degree, limit, outside_index, levels, suffix="", shards=None):
    outside = levels[outside_size][outside_index]
    neighbor_indices = allowed_indices(levels[degree])
    outside_edges = outside_size * (outside_size - 1) // 2 - edge_count(outside)
    order = outside_size + degree + 1
    module_name = f"Order67ResidualRootCuts{order}S{outside_index}{suffix}"
    outside_term = f"(atlasLevel{outside_size}Rows[{outside_index}]?.getD #[])"
    neighbor_term = f"(atlasLevel{degree}Rows[i.val]?.getD #[])"
    body = [
        "import Order67ResidualRootWidths",
        "import Order67ResidualDensityRootAtlas",
        "import Order67ResidualRootPairTables",
        "",
        "/-! Checked width cuts for one complementary nonneighbor atlas graph. -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
    ]
    count = 0
    shard_widths = 0
    shard_proofs = []
    shard_imports = []
    cut_names = {}

    def flush_shard():
        name = f"{module_name}Part{len(shard_imports) + 1}"
        src = "\n".join(body + shard_proofs + ["end Erdos151.Order67", ""]).encode()
        shards.append((ROOT / f"{name}.lean", src))
        shard_imports.append(f"import {name}")
        shard_proofs.clear()

    for index in neighbor_indices:
        neighbors = levels[degree][index]
        budget = max(0, limit - degree - outside_edges - edge_count(neighbors))
        cases = width_vectors(outside_size, neighbors, budget)
        count += len(cases)
        witnesses = [(list(widths), selected_rows(outside, neighbors, widths)) for widths in cases]
        evidence = ",\n      ".join(f"({widths}, {selection})" for widths, selection in witnesses)
        nterm = f"(atlasLevel{degree}Rows[{index}]?.getD #[])"
        cut_name = (
            f"cut{order}_{outside_index}_{index}{suffix.lower()}" if shards is not None else f"cut{index}"
        )
        cut_names[index] = cut_name
        declaration = "theorem" if shards is not None else "private theorem"
        proof = [
            f"{declaration} {cut_name} :",
            f"    residualRootWidthCertificateCheck {outside_size} {degree} {outside_term}",
            f"      {nterm}",
            f"      (residualRootEdgeBudget {outside_size} {degree} {outside_term} {nterm} {limit})",
            f"      residualRootCommon{outside_index} residualRootTouching{outside_index}",
            f"      [{evidence}] = true := by",
            "  decide +kernel",
            "",
        ]
        if shards is None:
            body.extend(proof)
        else:
            if shard_proofs and shard_widths + len(cases) > 20:
                flush_shard()
                shard_widths = 0
            shard_proofs.extend(proof)
            shard_widths += len(cases)
    if shard_proofs:
        flush_shard()
    body[0:0] = shard_imports
    header = (f"theorem residual_root_cuts_{order}_{outside_index}{suffix.lower()} "
              f"(i : Fin {len(levels[degree])}) (hi : i.val ∈ residualAtlasGood{degree})")
    branches = " | ".join(["hIndex"] * len(neighbor_indices))
    body.extend([
        header,
        "    {masks : Nat → Nat}",
        f"    (model : ResidualRootCutModel {outside_size} {degree} {outside_term} {neighbor_term}",
        f"      (residualRootEdgeBudget {outside_size} {degree} {outside_term} {neighbor_term} {limit}) masks)",
        f"    (pairWidth : ResidualRootPairWidthBound {outside_size} {degree} {neighbor_term} masks) : False := by",
        f"  simp only [residualAtlasGood{degree}, List.mem_cons, List.not_mem_nil, or_false] at hi",
        f"  rcases hi with {branches}",
        "  all_goals simp only [hIndex] at model pairWidth",
        *[f"  · exact residual_root_width_certificate_excludes model pairWidth "
          f"residual_root_pair_tables_{outside_index} _ {cut_names[i]}"
          for i in neighbor_indices],
        "",
        "end Erdos151.Order67",
        "",
    ])
    return ROOT / (module_name + ".lean"), "\n".join(body).encode(), count, len(neighbor_indices)


def emit_pair_tables(levels):
    body = [
        "import Order67ResidualRootCut",
        "import Order67TriangleFreeAtlasEightComplete",
        "import Mathlib.Tactic.IntervalCases",
        "",
        "/-! Checked packed pair-compatibility tables for the three outside graphs. -/",
        "namespace Erdos151.Order67",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 100000",
        "",
        "private def pairTableEntry (size : Nat) (outside : Array Nat) (common touching i : Nat) : Prop :=",
        "  residualRootPackedLookup common i = residualRootIntersectionCheck size outside i ∧",
        "    residualRootPackedLookup touching i = residualRootUnionCheck size outside i",
        "",
    ]
    outside_shapes = [(size, index) for size in (7, 8) for index in allowed_indices(levels[size])]
    for size, index in outside_shapes:
        outside = levels[size][index]
        mask_count = 1 << size
        block_count = mask_count // 32
        edges = [(1 << i) + (1 << j) for i, j in combinations(range(size), 2)
                 if not has_edge(outside, i, j)]
        nonedges = [(1 << i) + (1 << j) for i, j in combinations(range(size), 2)
                    if has_edge(outside, i, j)]
        common = sum(1 << m for m in range(mask_count) if all(m & e != e for e in edges))
        touching = sum(1 << m for m in range(mask_count) if all(m & e for e in nonedges))
        rows = f"(atlasLevel{size}Rows[{index}]?.getD #[])"
        terms = f"{rows} residualRootCommon{index} residualRootTouching{index}"
        body.extend([
            f"def residualRootCommon{index} : Nat := {common}",
            f"def residualRootTouching{index} : Nat := {touching}",
            "",
        ])
        for block in range(block_count):
            body.extend([
                f"private theorem pairTable{index}Block{block} :",
                f"    ∀ i : Fin 32, pairTableEntry {size} {terms} ({32 * block} + i.val) := by",
                "  unfold pairTableEntry",
                "  decide +kernel",
                "",
            ])
        body.extend([
            f"theorem residual_root_pair_tables_{index} : ResidualRootPackedTablesValid {size} {terms} := by",
            "  intro i",
            f"  have hi : i.val < {mask_count} := i.isLt",
            "  let low : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩",
            "  have hSplit : i.val = (i.val / 32) * 32 + low.val := by dsimp [low]; omega",
            f"  have hBlock : i.val / 32 < {block_count} := by omega",
            f"  change pairTableEntry {size} {terms} i.val",
            "  rw [hSplit]",
            "  generalize i.val / 32 = block at hBlock ⊢",
            "  interval_cases block <;> first",
            *[f"    | exact pairTable{index}Block{block} low" for block in range(block_count)],
            "",
        ])
    body.extend(["end Erdos151.Order67", ""])
    return ROOT / "Order67ResidualRootPairTables.lean", "\n".join(body).encode()


def emit_coverage(levels, cuts=ROOT_CUTS, suffix=""):
    body = [
        f"import Order67ResidualRootCuts{s + d + 1}S{i}{suffix}"
        for s, d, _ in cuts for i in allowed_indices(levels[s])
    ]
    body.extend(["", "/-! Compose the checked cuts for each residual order. -/", "namespace Erdos151.Order67", ""])
    for size, degree, limit in cuts:
        order = size + degree + 1
        outside_indices = allowed_indices(levels[size])
        outside = f"(atlasLevel{size}Rows[iS.val]?.getD #[])"
        neighbors = f"(atlasLevel{degree}Rows[iN.val]?.getD #[])"
        branches = " | ".join(["hIndex"] * len(outside_indices))
        body.extend([
            f"theorem residual_root_cut_coverage_{order}{suffix.lower()} (iS : Fin {len(levels[size])}) "
            f"(iN : Fin {len(levels[degree])})",
            f"    (hS : iS.val ∈ residualAtlasGood{size}) (hN : iN.val ∈ residualAtlasGood{degree})",
            "    {masks : Nat → Nat}",
            f"    (model : ResidualRootCutModel {size} {degree} {outside} {neighbors}",
            f"      (residualRootEdgeBudget {size} {degree} {outside} {neighbors} {limit}) masks)",
            f"    (pairWidth : ResidualRootPairWidthBound {size} {degree} {neighbors} masks) : False := by",
            f"  simp only [residualAtlasGood{size}, List.mem_cons, List.not_mem_nil, or_false] at hS",
            f"  rcases hS with {branches}",
            "  all_goals simp only [hIndex] at model",
            *[f"  · exact residual_root_cuts_{order}_{index}{suffix.lower()} iN hN model pairWidth"
              for index in outside_indices],
            "",
        ])
    body.extend(["end Erdos151.Order67", ""])
    return ROOT / f"Order67ResidualRootCutCoverage{suffix}.lean", "\n".join(body).encode()


def write_or_check(path, source, check):
    if check:
        if path.read_bytes().replace(b"\r\n", b"\n") != source:
            raise SystemExit(f"Certificate differs from generated source: {path.name}")
    else:
        path.write_bytes(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the emitted Lean sources bytewise")
    args = parser.parse_args()
    levels = json.loads(ATLAS.read_bytes())["levels"]
    write_or_check(*emit_pair_tables(levels), args.check)
    for cuts, suffix in ((ROOT_CUTS, ""), (STRONGER_CUTS, "Stronger")):
        write_or_check(*emit_coverage(levels, cuts, suffix), args.check)
        for outside_size, degree, limit in cuts:
            total_widths = total_shapes = 0
            for outside_index in allowed_indices(levels[outside_size]):
                shards = [] if suffix and outside_index == 215 else None
                path, source, width_count, shape_count = emit_group(
                    outside_size, degree, limit, outside_index, levels, suffix, shards
                )
                for shard in shards or ():
                    write_or_check(*shard, args.check)
                write_or_check(path, source, args.check)
                total_widths += width_count
                total_shapes += shape_count
            print(
                f"Order {outside_size + degree + 1}, edge limit {limit}, "
                f"{total_shapes} shapes, {total_widths} width vectors"
            )


if __name__ == "__main__":
    main()
