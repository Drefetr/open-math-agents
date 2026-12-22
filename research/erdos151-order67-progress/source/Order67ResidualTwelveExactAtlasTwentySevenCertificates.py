"""Generate kernel replays for the twelve-vertex (4,4) atlas at 27 edges."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

from Order67FourFiveEighteenEdge49Far27Replay import read_exteriors
from Order67ResidualRootCertificates import (
    ATLAS,
    allowed_indices,
    edge_count,
    has_edge,
    width_vectors,
)
from Order67TenResidueRootedCatalogue import completions, outside_tests


KERNEL = "Order67ResidualTwelveExactAtlasTwentySevenKernelSearch"
BRIDGE = "Order67ResidualTwelveExactAtlasTwentySevenKernelBridge"
PREFIX = "Order67ResidualTwelveExactAtlasTwentySeven"
EXPECTED = (32, 152, 16442, 8630, 542, 177)


def automorphisms(graph):
    groups = defaultdict(list)
    for v, row in enumerate(graph):
        key = (
            row.bit_count(),
            tuple(
                sorted(
                    graph[w].bit_count() for w in range(len(graph)) if row & (1 << w)
                )
            ),
        )
        groups[key].append(v)
    pairs = tuple(combinations(range(len(graph)), 2))
    for choices in product(*(permutations(part) for part in groups.values())):
        image = [0] * len(graph)
        for source, target in zip(groups.values(), choices, strict=True):
            for v, w in zip(source, target, strict=True):
                image[v] = w
        if all(
            has_edge(graph, v, w) == has_edge(graph, image[v], image[w])
            for v, w in pairs
        ):
            yield tuple(image)


def full_graph(near, exterior_complement, cut):
    degree = len(near)
    result = [0] * 12
    for i, j in combinations(range(12), 2):
        if i == 0:
            linked = j <= degree
        elif j <= degree:
            linked = has_edge(near, i - 1, j - 1)
        elif i <= degree:
            linked = has_edge(cut, i - 1, j - degree - 1)
        else:
            linked = not has_edge(exterior_complement, i - degree - 1, j - degree - 1)
        if linked:
            result[i] |= 1 << j
            result[j] |= 1 << i
    return result


def signatures(graph):
    degrees = [mask.bit_count() for mask in graph]
    return [
        (
            degrees[i],
            tuple(sorted(degrees[j] for j in range(12) if has_edge(graph, i, j))),
        )
        for i in range(12)
    ]


def embedding(graph, target, source_signatures, target_signatures):
    if Counter(source_signatures) != Counter(target_signatures):
        return None
    domains = [
        [j for j, target_sig in enumerate(target_signatures) if sig == target_sig]
        for sig in source_signatures
    ]
    order = sorted(range(12), key=lambda i: (len(domains[i]), i))
    assigned = [0] * 12

    def search(index, used):
        if index == 12:
            return tuple(assigned)
        i = order[index]
        for j in domains[i]:
            if used & (1 << j):
                continue
            if all(
                has_edge(graph, i, k) == has_edge(target, j, assigned[k])
                for k in order[:index]
            ):
                assigned[i] = j
                found = search(index + 1, used | (1 << j))
                if found is not None:
                    return found
        return None

    return search(0, 0)


def unpacked_key(masks):
    return int.from_bytes(bytes(masks), "big")


def directed_mask_images(size, permutation):
    return tuple(
        sum(1 << new for new, old in enumerate(permutation) if (mask >> old) & 1)
        for mask in range(1 << size)
    )


def encoded_array(arrays):
    return "#[" + ", ".join(f"#{list(array)}" for array in arrays) + "]"


def width_options(s, outside):
    _, _, triangles = outside_tests(outside)
    options = [[] for _ in range(s + 1)]
    for mask in range(1 << s):
        if all(mask & triangle != triangle for triangle in triangles):
            options[mask.bit_count()].append(mask)
    return options


def bucket_masks(options, first_width, records, leaf_limit):
    counts = Counter(masks[0] for masks, _ in records)
    batches = []
    batch = []
    work = 0
    for mask in options[first_width]:
        additional = counts[mask] + 1
        if batch and work + additional > leaf_limit:
            batches.append(batch)
            batch = []
            work = 0
        batch.append(mask)
        work += additional
    if batch:
        batches.append(batch)
    if not batches:
        batches.append([])
    return batches


def compare_column_filter(s, d, outside, near, profiles):
    triples = [
        triple
        for triple in combinations(range(d), 3)
        if all(not (near[i] >> j) & 1 for i, j in combinations(triple, 2))
    ]
    for records in profiles.values():
        for masks, (kind, *_) in records:
            degree_ok = all(
                s - 1 - outside[j].bit_count() + sum((mask >> j) & 1 for mask in masks)
                >= d
                for j in range(s)
            )
            triples_ok = all(
                masks[i] | masks[j] | masks[k] == (1 << s) - 1 for i, j, k in triples
            )
            if (kind == "isomorphism") != (degree_ok and triples_ok):
                raise ValueError(
                    f"Physical column filter disagrees with annotated cut {masks} (exit {kind})."
                )


def emit_assembly(groups, levels, batches, output_directory, degrees=(3, 4)):
    source = """import Order67ResidualTwelveExactAtlasTwentySevenPhysical
import Order67FourFiveEighteenEdge49Far27Replay
"""
    for module in batches:
        source += f"import {module}\n"
    source += """
/-! Exact atlas coverage for the 27-edge, twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
    for d in degrees:
        nlabel = "allAtlasThree" if d == 3 else "residualAtlasGood4"
        s = 11 - d
        outside = allowed_indices(levels[s])
        near = allowed_indices(levels[d])
        for index_s in outside:
            source += f"""private theorem coverOutside{index_s} (i : Fin {len(levels[d])}) (hi : i.val ∈ {nlabel}) :
    ResidualTwelveTwentySevenPairCovered {s} {d} (atlasLevel{s}Rows[{index_s}]?.getD #[])
      (atlasLevel{d}Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [{nlabel}, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with {" | ".join("hi" for _ in near)}
  all_goals simp only [hi]
"""
            for index_d in near:
                if (s, d, index_s, index_d) in groups:
                    source += f"  · exact ResidualTwelveTwentySeven.S{index_s}N{index_d}.pairCovered\n"
                else:
                    source += """  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
"""
            source += "\n"
        source += f"""theorem residual_twelve_twenty_seven_degree{d}_covered :
    ResidualTwelveTwentySevenCutsCovered {s} {d} {len(levels[s])} {len(levels[d])} atlasLevel{s}Rows atlasLevel{d}Rows
      residualAtlasGood{s} {nlabel} eighteenEdge49Far27Labels := by
  intro iS iN hi hj
  change ResidualTwelveTwentySevenPairCovered {s} {d} (atlasLevel{s}Rows[iS.val]?.getD #[])
    (atlasLevel{d}Rows[iN.val]?.getD #[]) eighteenEdge49Far27Labels
  simp only [residualAtlasGood{s}, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with {" | ".join("hi" for _ in outside)}
  all_goals simp only [hi]
"""
        for index_s in outside:
            source += f"  · exact coverOutside{index_s} iN hj\n"
        source += "\n"
    if len(degrees) == 2:
        source += """/-- The exterior atlas covers every twelve-vertex `(4,4)` graph with 27 edges. -/
theorem residual_twelve_twenty_seven_atlas {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 27) :
    ∃ B ∈ residualTwelveAtlasGraphs eighteenEdge49Far27Labels, Nonempty (G ≃g B) :=
  residual_twelve_twenty_seven_atlas_of_checked_cuts hG hGc hEdges
    residual_twelve_twenty_seven_degree3_covered residual_twelve_twenty_seven_degree4_covered

#print axioms residual_twelve_twenty_seven_atlas

"""
    else:
        source += (
            f"#print axioms residual_twelve_twenty_seven_degree{degrees[0]}_covered\n\n"
        )
    source += "end Erdos151.Order67\n"
    suffix = "" if len(degrees) == 2 else f"Degree{degrees[0]}"
    (
        output_directory / f"Order67ResidualTwelveExactAtlasTwentySeven{suffix}.lean"
    ).write_text(source, encoding="utf-8", newline="\n")


def rebuild_evidence(graph6, levels):
    """Enumerate all exact-width pair cuts and identify the physical target labels."""
    atlas = read_exteriors(graph6)
    by_degree_signature = defaultdict(list)
    for code, graph in atlas:
        sig = signatures(graph)
        by_degree_signature[tuple(sorted(sig))].append((code, graph, sig))

    fours = tuple(combinations(range(12), 4))
    counts, exits, targets = Counter(), Counter(), Counter()
    cases = []
    for d, s in ((3, 8), (4, 7)):
        for si in allowed_indices(levels[s]):
            outside = levels[s][si]
            edges, misses, _ = outside_tests(outside)
            options = width_options(s, outside)
            for ni in allowed_indices(levels[d]):
                near = levels[d][ni]
                budget = 27 - d - len(edges) - edge_count(near)
                for widths in width_vectors(s, near, budget):
                    if sum(widths) != budget:
                        continue
                    counts[d, "widths"] += 1
                    records = []
                    for masks in completions(near, widths, options, edges, misses):
                        graph = full_graph(near, outside, masks)
                        low = next(
                            (i for i, mask in enumerate(graph) if mask.bit_count() < d),
                            None,
                        )
                        independent = next(
                            (
                                four
                                for four in fours
                                if not any(
                                    has_edge(graph, a, b)
                                    for a, b in combinations(four, 2)
                                )
                            ),
                            None,
                        )
                        if low is not None:
                            reason = ("degree", low)
                        elif independent is not None:
                            reason = ("independent", independent)
                        else:
                            sig = signatures(graph)
                            matches = []
                            for code, target, target_sig in by_degree_signature[
                                tuple(sorted(sig))
                            ]:
                                image = embedding(graph, target, sig, target_sig)
                                if image is not None:
                                    matches.append((code, image))
                            if len(matches) != 1:
                                raise ValueError(
                                    f"Expected one atlas target for cut {masks}, found {len(matches)}."
                                )
                            code, image = matches[0]
                            reason = ("isomorphism", code, image)
                            targets[code] += 1
                        records.append((masks, reason))
                        exits[d, reason[0]] += 1
                    cases.append((d, si, ni, widths, records))
                    counts[d, "completions"] += len(records)
    if set(targets) != {code for code, _ in atlas}:
        raise ValueError(
            "The rooted isomorphism targets differ from the exterior atlas."
        )
    return dict(
        counts=sorted((d, tag, value) for (d, tag), value in counts.items()),
        exits=sorted((d, tag, value) for (d, tag), value in exits.items()),
        targets=sorted(targets.items()),
        cases=cases,
    )


def entries(s, d, outside, near, profiles, target_ids):
    far_perms, near_perms = tuple(automorphisms(outside)), tuple(automorphisms(near))
    far_images = tuple(directed_mask_images(s, perm) for perm in far_perms)

    @cache
    def route(masks):
        return min(
            (tuple(table[masks[i]] for i in near_perm), far_i, near_i)
            for far_i, table in enumerate(far_images)
            for near_i, near_perm in enumerate(near_perms)
        )

    reps = {}
    for raw_rows in profiles.values():
        for masks, (tag, *args) in raw_rows:
            if tag != "isomorphism":
                continue
            target, image = args
            rep, far_index, near_index = route(tuple(masks))
            reordered = [
                image[0],
                *(image[1 + i] for i in near_perms[near_index]),
                *(image[1 + d + i] for i in far_perms[far_index]),
            ]
            old = reps.setdefault(rep, (target_ids[target], reordered))
            assert old[0] == target_ids[target]
    ordered = sorted(reps)
    ids = {masks: i for i, masks in enumerate(ordered)}
    profile_routes = {}
    for widths, rows in profiles.items():
        by_first = defaultdict(list)
        for masks, (tag, *_) in rows:
            if tag == "isomorphism":
                rep, far_index, near_index = route(tuple(masks))
                by_first[masks[0]].append(
                    (unpacked_key(masks), ids[rep], far_index, near_index)
                )
        profile_routes[widths] = by_first
    witnesses = [(mask, *reps[mask]) for mask in ordered]
    return far_perms, near_perms, witnesses, profile_routes


def rcases_rows(name, proof_names, focus):
    if len(proof_names) == 1:
        return f"  subst {focus}\n  exact {proof_names[0]}\n"
    return (
        f"  rcases {name} with "
        + " | ".join("rfl" for _ in proof_names)
        + "\n"
        + "".join(f"  · exact {proof}\n" for proof in proof_names)
    )


def make_kernel(
    stem,
    s,
    d,
    outside,
    near,
    far_perms,
    near_perms,
    witnesses,
    profiles,
    routes,
    leaf_limit,
):
    options = width_options(s, outside)
    edges, misses, _ = outside_tests(outside)
    common = sum(
        1 << mask
        for mask in range(1 << s)
        if all((mask & edge) != edge for edge in edges)
    )
    touching = sum(
        1 << mask for mask in range(1 << s) if all(mask & miss for miss in misses)
    )
    source = f"""namespace Erdos151.Order67.ResidualTwelveTwentySeven.Kernel{stem}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def outside : Array Nat := #{list(outside)}
def near : Array Nat := #{list(near)}
def farPerms : Array (Array Nat) := {encoded_array(far_perms)}
def nearPerms : Array (Array Nat) := {encoded_array(near_perms)}
def witnessMasks : Array (List Nat) := #{[list(masks) for masks, _, _ in witnesses]}
def options : Array (List Nat) := #{options}
def common : Nat := {common}
def touching : Nat := {touching}

"""
    for widths, by_first in sorted(routes.items()):
        name = "_".join(map(str, widths))
        source += f"def select{name} : Nat → Array MaskRoute\n"
        for first, records in sorted(by_first.items()):
            source += f"  | {first} => #[\n"
            source += ",\n".join(
                "    ⟨" + ", ".join(map(str, c)) + "⟩" for c in sorted(records)
            )
            source += "\n  ]\n"
        source += f"""  | _ => #[]

def accept{name} (m : Nat → Nat) : Bool :=
  leaf {s} {d} outside near farPerms nearPerms witnessMasks (select{name} (m 0)) m

"""
        pair = "(packedCompatible near common touching)"
        buckets = bucket_masks(options, widths[0], profiles[widths], leaf_limit)
        theorem = f"""theorem checked{name} : search {pair} accept{name} 0
    (rowDomains options {list(widths)}) (fun _ => 0) = true := by"""
        if len(buckets) == 1:
            source += theorem + " decide +kernel\n\n"
        else:
            rest = [options[w] for w in widths[1:]]
            for i, bucket in enumerate(buckets):
                source += f"""private theorem bucket{name}_{i} : search {pair} accept{name} 0
    {list([bucket, *rest])} (fun _ => 0) = true := by decide +kernel

"""
            source += (
                theorem
                + f"""
  apply search_of_first_row_buckets (buckets := {buckets}) (by decide +kernel)
  intro choices h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
"""
            )
            source += (
                rcases_rows(
                    "h", [f"bucket{name}_{i}" for i in range(len(buckets))], "choices"
                )
                + "\n"
            )
    return source + f"end Erdos151.Order67.ResidualTwelveTwentySeven.Kernel{stem}\n"


def make_graph(stem, s, d, i_s, witnesses, profiles):
    kn = "Kernel" + stem
    source = f"""namespace Erdos151.Order67.ResidualTwelveTwentySeven.{stem}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := {kn}.outside
abbrev near := {kn}.near

private theorem outside_eq : atlasLevel{s}Rows[{i_s}]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid {s} outside {kn}.common {kn}.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_{i_s}

private theorem optionsChecked : ResidualRootWidthOptionsValid {s} outside {kn}.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : {kn}.farPerms.all (residualRootRelabelCheck {s} outside) = true := by decide +kernel
private theorem nearChecked : {kn}.nearPerms.all (residualRootRelabelCheck {d} near) = true := by decide +kernel

"""
    chunks = [witnesses[i : i + 24] for i in range(0, len(witnesses), 24)] or [[]]
    for i, chunk in enumerate(chunks):
        rows = ",\n".join(
            f"  ⟨{list(masks)}, .iso {target} #{image}⟩"
            for masks, target, image in chunk
        )
        source += f"""private def witnesses{i} : Array (ResidualTwelveAtlasRow {s} {d}) := #[
{rows}
]

private theorem witnesses{i}Checked :
    witnesses{i}.all (residualTwelveAtlasRowCheck {s} {d} outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

"""
    concatenated = " ++ ".join(f"witnesses{i}" for i in range(len(chunks)))
    checked = ", ".join(f"witnesses{i}Checked" for i in range(len(chunks)))
    source += f"""private def witnesses := {concatenated}

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck {s} {d} outside near eighteenEdge49Far27Labels) = true := by
  simp only [witnesses, Array.all_append, {checked}, Bool.true_and]

private theorem witnessMasks_eq : {kn}.witnessMasks = witnesses.map (·.masks) := by decide +kernel

"""
    width_list = sorted(profiles)
    width_proofs = []
    for widths in width_list:
        name = "_".join(map(str, widths))
        width_proofs.append("width" + name)
        source += f"""private theorem width{name} :
    ResidualTwelveTwentySevenProfileCovered {s} {d} outside near {list(widths)} eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := {d}) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := {kn}.select{name}) (accept := {kn}.accept{name})
  · intro masks
    unfold {kn}.accept{name} residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq] <;> rfl
  · exact {kn}.checked{name}

"""
    source += f"""theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered {s} {d} outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := {list(map(list, width_list))}) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
"""
    source += rcases_rows("hw", width_proofs, "w")
    return source + f"\nend Erdos151.Order67.ResidualTwelveTwentySeven.{stem}\n"


def main():
    parser = argparse.ArgumentParser()
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--graph6", type=Path, help="The McKay r44_12 graph6 catalogue")
    inputs.add_argument(
        "--evidence", type=Path, help="Reuse a previously generated rooted census"
    )
    parser.add_argument("--save-evidence", type=Path)
    parser.add_argument("--save-groups", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--batch-rows", type=int, default=1100)
    parser.add_argument("--bucket-leaves", type=int, default=192)
    args = parser.parse_args()
    levels = json.loads(ATLAS.read_bytes())["levels"]
    receipt = (
        rebuild_evidence(args.graph6, levels)
        if args.graph6
        else json.loads(args.evidence.read_bytes())
    )
    if args.save_evidence:
        args.save_evidence.write_text(
            json.dumps(receipt, separators=(",", ":")) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    target_ids = {
        code: index for index, (code, _) in enumerate(sorted(receipt["targets"]))
    }
    groups = defaultdict(dict)
    for d, index_s, index_d, widths, records in receipt["cases"]:
        groups[11 - d, d, index_s, index_d][tuple(widths)] = records
    args.output.mkdir(parents=True, exist_ok=True)
    kernel_modules, graph_modules = [], []
    data, geometry, work = [], [], 0
    by_degree = defaultdict(list)
    last_degree = None
    group_records = []

    def flush():
        if not data:
            return
        kernel = f"{PREFIX}KernelBatch{len(kernel_modules):02}"
        graph = f"{PREFIX}GraphBatch{len(graph_modules):02}"
        kernel_header = f"import {KERNEL}\n\n/-! Exhaustive Boolean cut checks for the 27-edge atlas. -/\n\n"
        graph_header = (
            f"import {kernel}\nimport {BRIDGE}\nimport Order67ResidualRootPairTables\n"
            "import Order67FourFiveEighteenEdge49Far27Replay\n\n"
            "/-! Lift the checked cuts through their concrete rooted isomorphisms. -/\n\n"
        )
        (args.output / f"{kernel}.lean").write_text(
            kernel_header + "\n".join(data), encoding="utf-8", newline="\n"
        )
        (args.output / f"{graph}.lean").write_text(
            graph_header + "\n".join(geometry), encoding="utf-8", newline="\n"
        )
        kernel_modules.append(kernel)
        graph_modules.append(graph)
        data.clear()
        geometry.clear()

    total_representatives = 0
    for (s, d, i_s, i_n), profiles in sorted(
        groups.items(), key=lambda x: (x[0][1], *x[0][2:])
    ):
        outside, near = levels[s][i_s], levels[d][i_n]
        compare_column_filter(s, d, outside, near, profiles)
        far_perms, near_perms, witnesses, routes = entries(
            s, d, outside, near, profiles, target_ids
        )
        total_representatives += len(witnesses)
        count = sum(map(len, profiles.values()))
        if (work + count > args.batch_rows or d != last_degree) and data:
            flush()
            work = 0
        last_degree = d
        stem = f"S{i_s}N{i_n}"
        data.append(
            make_kernel(
                stem,
                s,
                d,
                outside,
                near,
                far_perms,
                near_perms,
                witnesses,
                profiles,
                routes,
                args.bucket_leaves,
            )
        )
        geometry.append(make_graph(stem, s, d, i_s, witnesses, profiles))
        work += count
        module = f"{PREFIX}GraphBatch{len(graph_modules):02}"
        if module not in by_degree[d]:
            by_degree[d].append(module)
        record = dict(
            batch=len(kernel_modules),
            degree=d,
            far=i_s,
            near=i_n,
            profiles=len(profiles),
            completions=count,
            representatives=len(witnesses),
        )
        group_records.append(record)
        print(json.dumps(record), flush=True)
    flush()
    observed = (
        len(groups),
        len(receipt["cases"]),
        sum(len(rows) for *_, rows in receipt["cases"]),
        sum(value for _, value in receipt["targets"]),
        total_representatives,
        len(target_ids),
    )
    if observed != EXPECTED:
        raise ValueError(f"Rooted census mismatch: {observed!r} != {EXPECTED!r}")
    if args.save_groups:
        args.save_groups.write_text(
            "".join(json.dumps(record) + "\n" for record in group_records),
            encoding="utf-8",
            newline="\n",
        )
    for d in (3, 4):
        emit_assembly(groups, levels, by_degree[d], args.output, degrees=(d,))
    final_source = f"""import {PREFIX}Degree3
import {PREFIX}Degree4

/-! Exact atlas coverage for the 27-edge, twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph

theorem residual_twelve_twenty_seven_atlas {{G : SimpleGraph (Fin 12)}} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 27) :
    ∃ B ∈ residualTwelveAtlasGraphs eighteenEdge49Far27Labels, Nonempty (G ≃g B) :=
  residual_twelve_twenty_seven_atlas_of_checked_cuts hG hGc hEdges
    residual_twelve_twenty_seven_degree3_covered residual_twelve_twenty_seven_degree4_covered

#print axioms residual_twelve_twenty_seven_atlas

end Erdos151.Order67
"""
    (args.output / f"{PREFIX}.lean").write_text(
        final_source, encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    main()
