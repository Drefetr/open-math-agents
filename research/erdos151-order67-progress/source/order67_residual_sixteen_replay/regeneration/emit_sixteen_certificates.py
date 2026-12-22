"""Emit independently checked sparse-width certificates for the 16-vertex cut."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

def has_edge(rows, i, j):
    return bool(rows[i] & (1 << j))


def allowed_indices(level):
    return [i for i, rows in enumerate(level) if not any(
        all(not has_edge(rows, x, y) for x, y in combinations(four, 2))
        for four in combinations(range(len(rows)), 4)
    )]


def width_options(outside, width):
    triangles = [sum(1 << i for i in triple)
                 for triple in combinations(range(len(outside)), 3)
                 if all(not has_edge(outside, i, j) for i, j in combinations(triple, 2))]
    return [mask for mask in range(1 << len(outside))
            if mask.bit_count() == width and all(mask & tri != tri for tri in triangles)]


def automorphisms(rows):
    vertices = range(len(rows))
    pairs = list(combinations(vertices, 2))
    return [p for p in permutations(vertices)
            if all(has_edge(rows, i, j) == has_edge(rows, p[i], p[j]) for i, j in pairs)]


def sparse_cover(profiles, perms):
    def matched(witness, profile):
        return any(all(witness["widths"][i] == profile["widths"][p[i]]
                       for i in witness["selected_rows"]) for p in perms)

    covers = [{i for i, profile in enumerate(profiles) if matched(witness, profile)}
              for witness in profiles]
    remaining = set(range(len(profiles)))
    selected = []
    while remaining:
        choice = min(range(len(profiles)), key=lambda i: (
            Fraction(-len(covers[i] & remaining), 50 + profiles[i]["nodes"]), profiles[i]["nodes"], i,
        ))
        remaining.difference_update(covers[choice])
        selected.append(profiles[choice])
    return selected


def pack(outside):
    pairs = list(combinations(range(8), 2))
    edges = [(1 << i) | (1 << j) for i, j in pairs if not has_edge(outside, i, j)]
    nonedges = [(1 << i) | (1 << j) for i, j in pairs if has_edge(outside, i, j)]
    return (sum(1 << m for m in range(256) if all((m & e) != e for e in edges)),
            sum(1 << m for m in range(256) if all(m & e for e in nonedges)))


def witness_parts(witness):
    rows = witness["selected_rows"]
    widths = [width if i in rows else 0 for i, width in enumerate(witness["widths"])]
    triples = "[" + ", ".join(str(tuple(triple)) for triple in witness["triples"]) + "]"
    return str(widths), str(rows), triples


def emit_case(s, n, outside, neighbors, profiles, perms, directory, cached):
    stem = f"Order67ResidualSixteenS{s}N{n}" + ("Cached" if cached else "")
    common, touching = pack(outside)
    checks = sparse_cover(profiles, perms)
    shape = f"#{outside} #{neighbors}"
    packed = f"{common} {touching}"
    header = (
        "/-! Generated sparse-rooted cut witnesses. -/\n"
        "namespace Erdos151.Order67\n"
        "set_option maxHeartbeats 0\n"
        "set_option maxRecDepth 100000\n\n"
    )
    option_import = "import Order67ResidualRootPackedWidthOptions\n" if cached else ""
    witness_check = (f"residualRootTripleWidthWitnessCheckWithOptions 8 7 #{neighbors} {packed}"
                     f" residualRootWidthOptions{s}" if cached else
                     f"residualRootTripleWidthWitnessCheck 8 7 {shape} {packed}")
    witness_check_def = ("residualRootTripleWidthWitnessCheckWithOptions" if cached else
                         "residualRootTripleWidthWitnessCheck")
    for i, witness in enumerate(checks):
        widths, selected, triples = witness_parts(witness)
        contents = "import Order67ResidualRootTripleWidths\n" + option_import + "\n" + header
        query = (f"{witness_check} [({widths}, {selected}, {triples})]" if cached else
                 f"residualRootOneWidthCheckWithTriples 8 7 {shape} {packed}\n"
                 f"      {widths} {selected} {triples}")
        contents += f"""theorem {stem}Check{i} :
    {query} = true := by
  decide +kernel

end Erdos151.Order67
"""
        (directory / f"{stem}Check{i}.lean").write_text(contents, encoding="ascii")

    contents = "import Order67ResidualSixteenOrbit\nimport Order67ResidualRootPairTables\n" + option_import
    for i in range(len(checks)):
        contents += f"import {stem}Check{i}\n"
    contents += "\n" + header
    witness_terms = ",\n  ".join("(" + ", ".join(witness_parts(witness)) + ")" for witness in checks)
    perm_terms = ",\n  ".join(f"!{list(perm)}" for perm in perms)
    numeric_lemmas = ", ".join(f"{stem}Check{i}" for i in range(len(checks)))
    if numeric_lemmas:
        numeric_lemmas = ", " + numeric_lemmas
    simplifiers = f"{witness_check_def}, witnesses, List.all_cons, List.all_nil, Bool.and_true"
    prove_checked = f"  simp only [{simplifiers}{numeric_lemmas}]"
    if cached and checks:
        hypotheses = " ".join(f"h{i}" for i in range(len(checks)))
        simp_hypotheses = ", ".join(hypotheses.split())
        prove_checked = "\n".join(f"  have h{i} := {stem}Check{i}" for i in range(len(checks)))
        prove_checked += f"\n  simp only [{simplifiers}] at {hypotheses} ⊢"
        extra = ", Bool.true_and" if len(checks) > 1 else ""
        prove_checked += f"\n  simp only [{simp_hypotheses}{extra}]"
    exclusion = "residual_sixteen_covered_orbit_widths_excluded" + ("_with_options" if cached else "")
    options = f" residual_root_width_options_{s}" if cached else ""
    contents += f"""private def witnesses : List ResidualRootTripleWidthWitness := [
  {witness_terms}]

private def perms : List (Fin 7 -> Fin 7) := [
  {perm_terms}]

private theorem validPerms :
    perms.all (residualRootNeighborPermCheck #{neighbors}) = true := by
  decide +kernel

private theorem cover :
    residualSixteenOrbitWidthsCovered {shape} perms witnesses = true := by
  decide +kernel

private theorem checked :
    {witness_check} witnesses = true := by
{prove_checked}

theorem {stem}Excluded {{masks : Nat -> Nat}}
    (model : ResidualSixteenCutModel {shape} masks) : False := by
  exact {exclusion} model
    residual_root_pair_tables_{s}{options} perms witnesses validPerms cover checked

end Erdos151.Order67
"""
    (directory / f"{stem}.lean").write_text(contents, encoding="utf-8", newline="\n")
    return len(checks)


def emit_complete(outside_ids, neighbor_ids, directory, cached):
    suffix = "Cached" if cached else ""
    theorem_suffix = "" if cached else "_uncached"
    cases = [f"Order67ResidualSixteenS{s}N{n}{suffix}" for s in outside_ids for n in neighbor_ids]
    contents = "".join(f"import {name}\n" for name in cases)
    numbered_cases = "\n".join(f"  · exact {name}Excluded model" for name in cases)
    outside_split = " | ".join("hs" for _ in outside_ids)
    neighbor_split = " | ".join("hn" for _ in neighbor_ids)
    contents += f"""
/-! Assemble all checked minimum-degree cut cases at order sixteen. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SimpleGraph

theorem residual_sixteen_cut_exclusion{theorem_suffix} : ResidualSixteenCutExclusion := by
  intro iS iN hS hN masks model
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hS
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hS with {outside_split} <;> rcases hN with {neighbor_split}
  all_goals rw [hs, hn] at model
{numbered_cases}

theorem residual_sixteen_edges_ge_60{theorem_suffix} {{G : SimpleGraph (Fin 16)}} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) : 60 ≤ G.edgeFinset.card :=
  residual_sixteen_edges_ge_60_of_checked_cuts hG hGc residual_sixteen_cut_exclusion{theorem_suffix}

end Erdos151.Order67
"""
    (directory / f"Order67ResidualSixteenChecked{suffix}.lean").write_text(
        contents, encoding="utf-8", newline="\n",
    )


def main():
    here = Path(__file__).parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", required=True, type=Path)
    parser.add_argument("--profiles", type=Path, default=here / "sparse_cuts.json")
    parser.add_argument("--output", type=Path, default=here / "generated")
    parser.add_argument("--outside", type=int)
    parser.add_argument("--neighbors", type=int)
    parser.add_argument("--cached", action="store_true")
    args = parser.parse_args()

    levels = json.loads(args.atlas.read_bytes())["levels"]
    cases = defaultdict(list)
    for record in json.loads(args.profiles.read_bytes()):
        cases[record["outside"], record["neighbors"]].append(record)
    args.output.mkdir(parents=True, exist_ok=True)
    outside_ids = allowed_indices(levels[8])
    neighbor_ids = allowed_indices(levels[7])
    certificate_count = 0
    for n in neighbor_ids:
        if args.neighbors is not None and n != args.neighbors:
            continue
        neighbors = levels[7][n]
        perms = automorphisms(neighbors)
        for s in outside_ids:
            if args.outside is not None and s != args.outside:
                continue
            count = emit_case(s, n, levels[8][s], neighbors, cases[s, n], perms, args.output, args.cached)
            certificate_count += count
            print(f"S{s}/N{n}: {len(cases[s, n])} widths, {len(perms)} permutations, {count} checks")
    if args.outside is None and args.neighbors is None:
        emit_complete(outside_ids, neighbor_ids, args.output, args.cached)
    print(f"Generated {certificate_count} checks")


if __name__ == "__main__":
    main()
