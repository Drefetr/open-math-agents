"""Emit exact rooted-cut isomorphism witnesses for the low-edge (3,5) atlas."""

import argparse
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path

from Order67PackingCheck import graph6_neighbors
from Order67ResidualRootCertificates import ATLAS, edge_count, has_edge


DEFAULT_CODES = (b"KQ`?pMCQ?bcU", b"K``@OkcEICoL", b"KoCIHaO@XDHB")
FAR_INDICES = (211, 215, 243)
PREFIX = "Order67TriangleFreeTwelveLowAtlas"


def induced(rows, vertices, complement=False):
    return tuple(sum(1 << j for j, y in enumerate(vertices)
                     if x != y and has_edge(rows, x, y) != complement)
                 for x in vertices)


def signatures(rows):
    degrees = tuple(row.bit_count() for row in rows)
    return tuple((degrees[i], tuple(sorted(degrees[j] for j in range(len(rows))
                                           if has_edge(rows, i, j))))
                 for i in range(len(rows)))


@lru_cache(maxsize=None)
def isomorphisms(source, target):
    source_sig, target_sig = signatures(source), signatures(target)
    if sorted(source_sig) != sorted(target_sig):
        return ()
    domains = [[j for j, value in enumerate(target_sig) if value == sig] for sig in source_sig]
    order = sorted(range(len(source)), key=lambda i: (len(domains[i]), i))
    image = [0] * len(source)

    def extend(level, used):
        if level == len(order):
            yield tuple(image)
            return
        i = order[level]
        for j in domains[i]:
            if used & (1 << j):
                continue
            if all(has_edge(source, i, k) == has_edge(target, j, image[k])
                   for k in order[:level]):
                image[i] = j
                yield from extend(level + 1, used | (1 << j))

    return tuple(extend(0, 0))


def chunks(values, size):
    return [values[i:i + size] for i in range(0, len(values), size)]


def nat_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def header(imports, description):
    return ("".join(f"import {name}\n" for name in imports) + f"""
/-! {description} -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

""")


def write_module(output, plan, name, content):
    output.mkdir(parents=True, exist_ok=True)
    (output / f"{name}.lean").write_text(content, encoding="utf-8", newline="\n")
    plan.append(name)
    return name


def write_plan(output, plan, cases, inputs, parameters):
    files = [f"{name}.lean" for name in plan]
    hashes = {name: sha256((output / name).read_bytes()).hexdigest() for name in files}
    directory = Path(__file__).resolve().parent
    source_hashes = {
        name: sha256((directory / name).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for name in inputs
    }
    payload = {
        "toolchain": {
            "lean": "4.33.1",
            "lean_revision": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
            "mathlib_revision": "0df444a360eaa60ab8c11dca51a86af692955474",
        },
        "parameters": parameters,
        "modules": plan,
        "cases": cases,
        "source_sha256_lf": source_hashes,
        "sha256": hashes,
    }
    (output / "plan.json").write_text(json.dumps(payload, indent=2) + "\n",
                                      encoding="utf-8", newline="\n")


def find_rows(targets, far_graphs):
    """Use every degree-three root and every atlas labeling of its sides."""
    witnesses = defaultdict(dict)
    for target, graph in enumerate(targets):
        for root, row in enumerate(graph):
            if row.bit_count() != 3:
                continue
            near = [i for i in range(12) if has_edge(graph, root, i)]
            far = [i for i in range(12) if i != root and not has_edge(graph, root, i)]
            subgraph = induced(graph, far)
            found = False
            for index in FAR_INDICES:
                for image in isomorphisms(far_graphs[index], subgraph):
                    found = True
                    exterior = tuple(far[i] for i in image)
                    for link in permutations(near):
                        masks = tuple(sum(1 << j for j, y in enumerate(exterior) if has_edge(graph, x, y))
                                      for x in link)
                        relabel = (target, (root, *link, *exterior))
                        cases = witnesses[index]
                        cases[masks] = min(relabel, cases.get(masks, relabel))
            if not found:
                raise ValueError(f"No eight-vertex atlas label for target {target}, root {root}")
    return witnesses


def emit_side(output, plan, index, exterior, witnesses, batch):
    module = f"{PREFIX}S{index}"
    scope = f"TriangleFreeTwelveS{index}"
    close = f"\nend {scope}\nend Erdos151.Order67\n"
    complement = induced(exterior, range(8), complement=True)
    text = header([f"{PREFIX}Witnesses"], "Labeled rooted cut witnesses.")
    text += f"""namespace {scope}

abbrev far := atlasLevel8Rows[{index}]?.getD #[]
abbrev outside := #{nat_list(complement)}
abbrev budget : Nat := {18 - edge_count(exterior)}
"""
    parts = list(chunks(sorted(witnesses.items()), batch))
    for number, rows in enumerate(parts):
        text += f"\ndef part{number} : List TriangleFreeTwelveCutWitness := [\n"
        text += ",\n".join(f"  ⟨{nat_list(masks)}, {target}, #{nat_list(images)}⟩"
                            for masks, (target, images) in rows)
        text += "\n]\n"
    all_rows = " ++ ".join(f"part{n}" for n in range(len(parts))) if parts else "[]"
    text += f"\nabbrev rows : List TriangleFreeTwelveCutWitness := {all_rows}\n"
    data = write_module(output, plan, f"{module}Data", text + close)

    checks = []
    for number in range(len(parts)):
        text = header([data], "Kernel replay of the labeled graph isomorphisms.")
        text += f"""namespace {scope}

theorem part{number}Checked : part{number}.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
  decide +kernel
"""
        checks.append(write_module(output, plan, f"{module}Witness{number:02}", text + close))
    text = header([data], "Coverage of all exact rooted cuts on this exterior.")
    text += f"""namespace {scope}

theorem cutsChecked :
    triangleFreeTwelveRootRowsCovered far outside budget (rows.map TriangleFreeTwelveCutWitness.masks) = true := by
  decide +kernel
"""
    search = write_module(output, plan, f"{module}Search", text + close)

    text = header([search, *checks], "Assemble the checked rows for one exterior graph.")
    text += f"""namespace {scope}

theorem witnessesChecked : rows.all (triangleFreeTwelveCutWitnessCheck outside) = true := by
"""
    if parts:
        labels = ", ".join(f"part{n}Checked" for n in range(len(parts)))
        text += f"  simp only [rows, List.all_append, {labels}, Bool.true_and]\n"
    else:
        text += "  rfl\n"
    write_module(output, plan, module, text + close)


def emit_atlas(output, plan):
    text = header([f"{PREFIX}Physical", f"{PREFIX}Semantics", *(f"{PREFIX}S{i}" for i in FAR_INDICES)],
                  "The checked atlas of twelve-vertex (3,5) graphs with at most 21 edges.")
    text += """open SimpleGraph

theorem triangle_free_twelve_low_cuts_covered :
    TriangleFreeTwelveLowCutsCovered (residualTwelveAtlasGraphs triangleFreeTwelveLowGraphs) := by
  unfold TriangleFreeTwelveLowCutsCovered
  intro i hi masks
  dsimp only
  intro hBound hCol hWidth hTotal hFree hFreeC _
  obtain ⟨hRows, hPair, hLeaf⟩ := triangle_free_twelve_root_checks_of_model
    (triangle_free_twelve_outside_complement i hi) hFree hFreeC hBound hWidth hTotal hCol
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h
"""
    for i in FAR_INDICES:
        scope = f"TriangleFreeTwelveS{i}"
        text += f"""  · have hIndex : i = ⟨{i}, by decide⟩ := Fin.ext h
    subst i
    have hBudget : 21 - 3 - (atlasGraphOfRows (n := 8) {scope}.far).edgeFinset.card = {scope}.budget := by
      decide +kernel
    have hOutside : triangleFreeTwelveOutside ⟨{i}, by decide⟩ = {scope}.outside := by
      decide +kernel
    have hCheckedLeaf : triangleFreeTwelveRootLeaf {scope}.far {scope}.outside
        {scope}.budget (fun j => masks j.val) = true := by
      simpa only [hBudget, hOutside, {scope}.far] using hLeaf
    rw [hOutside]
    exact triangle_free_twelve_cut_iso_of_checks {scope}.rows masks hRows hPair hCheckedLeaf
      {scope}.cutsChecked {scope}.witnessesChecked
"""
    text += """
theorem triangle_free_twelve_low_atlas {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 21) :
    ∃ B ∈ residualTwelveAtlasGraphs triangleFreeTwelveLowGraphs, Nonempty (G ≃g B) :=
  triangle_free_twelve_low_atlas_of_checked_cuts hG hGc hEdges triangle_free_twelve_low_cuts_covered

#print axioms triangle_free_twelve_low_atlas

end Erdos151.Order67
"""
    write_module(output, plan, PREFIX, text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--batch", type=int, default=48)
    args = parser.parse_args()
    if args.batch < 1:
        parser.error("--batch must be positive")
    targets = [tuple(graph6_neighbors(code, 12, 21 if i < 2 else 20))
               for i, code in enumerate(DEFAULT_CODES)]
    levels = json.loads(ATLAS.read_bytes())["levels"]
    far_graphs = {i: tuple(levels[8][i]) for i in FAR_INDICES}
    witnesses = find_rows(targets, far_graphs)
    counts = {i: len(witnesses[i]) for i in FAR_INDICES}
    if counts != {211: 36, 215: 0, 243: 192}:
        raise ValueError(f"Unexpected rooted cut counts: {counts}")
    plan = []
    for i in FAR_INDICES:
        emit_side(args.output, plan, i, far_graphs[i], witnesses[i], args.batch)
    emit_atlas(args.output, plan)
    write_plan(args.output, plan, counts, [
        "Order67TriangleFreeTwelveLowAtlasCertificates.py",
        "Order67TriangleFreeTwelveLowAtlasCheck.lean",
        "Order67TriangleFreeTwelveLowAtlasData.lean",
        "Order67TriangleFreeTwelveLowAtlasPhysical.lean",
        "Order67TriangleFreeTwelveLowAtlasSemantics.lean",
        "Order67TriangleFreeTwelveLowAtlasWitnesses.lean",
        ATLAS.name,
        "Order67PackingCheck.py",
        "Order67ResidualRootCertificates.py",
    ], {"batch": args.batch})


if __name__ == "__main__":
    main()
