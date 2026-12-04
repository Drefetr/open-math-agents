"""Generate the ordinary-unique exclusion witnesses for the 19-vertex, 57-edge graph."""

import argparse
from itertools import combinations
from pathlib import Path
import tarfile

from Order67NineAnchor52Check import independent_masks, possible_unique_count
from Order67PackingCheck import CATALOGUE_SHA256, graph6_neighbors
from Order67ThreeHighCheck import check_hash


ORDER = 19
EDGES = 57
SOURCE_NAME = "Order67NineAnchorNineteenUniqueWitnessData.lean"


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def forced_edges(adjacency):
    universe = (1 << len(adjacency)) - 1
    witnesses = {}
    for x, y in combinations(range(len(adjacency)), 2):
        common = adjacency[x] & adjacency[y]
        if not adjacency[x] & (1 << y) or not common:
            continue
        missed = universe & ~(adjacency[x] | adjacency[y])
        triple = next(independent_masks(adjacency, 3, missed), 0)
        if triple:
            witness = next(vertices(common)), tuple(vertices(triple))
            witnesses[x, y] = witness
            witnesses[y, x] = witness
    return witnesses


def exclusions(adjacency):
    witnesses = forced_edges(adjacency)
    for x in range(len(adjacency)):
        for y, z in combinations(range(len(adjacency)), 2):
            if (x, y) in witnesses and (x, z) in witnesses and adjacency[y] & (1 << z):
                yield x, y, z, witnesses[x, y], witnesses[x, z]
                break


def lean_witness(witness):
    common, missed = witness
    entries = ", ".join(map(str, missed))
    return f"⟨{common}, {{{entries}}}⟩"


def source(adjacency):
    excluded = list(exclusions(adjacency))
    if len(excluded) + possible_unique_count(adjacency) != ORDER:
        raise ValueError("The exclusion witnesses disagree with the independent candidate count.")
    if len(excluded) != ORDER:
        raise ValueError("At least one vertex still qualifies as an ordinary unique.")
    rows = ", ".join(map(str, adjacency))
    entries = ",\n".join(
        f"  ({x}, ⟨{y}, {z}, {lean_witness(left)}, {lean_witness(right)}⟩)"
        for x, y, z, left, right in excluded
    )
    return f"""import Order67NineAnchorUniqueWitnesses
import Order67TriangleFreeAtlasEightBase

/-! Generated witnesses for the order-19, 57-edge Ramsey graph. -/
namespace Erdos151.Order67

def nineteenUniqueWitnessRows : Array Nat := #[{rows}]

private def nineteenUniqueWitnessData : List (Fin 19 × NineUniqueExclusion 19) := [
{entries}]

def nineteenUniqueWitnessGraph : SimpleGraph (Fin 19) := atlasGraphOfRows nineteenUniqueWitnessRows

instance : DecidableRel nineteenUniqueWitnessGraph.Adj :=
  inferInstanceAs (DecidableRel (atlasGraphOfRows nineteenUniqueWitnessRows).Adj)

set_option maxHeartbeats 0 in
theorem nineteen_unique_excluded_vertices_card :
    (nineUniqueExcludedVertices nineteenUniqueWitnessGraph nineteenUniqueWitnessData).card = 19 := by
  decide +kernel

open Finset SimpleGraph TwelveAnchorFloor in
open Classical in
theorem nineteen_labeled_residue_unique_sum_eq_zero {{G : SimpleGraph (Fin 67)}} {{I : Finset (Fin 67)}}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (f : Fin 19 ↪ Fin 67)
    (hR : univ.map f = residue (G := G) I)
    (hRel : ∀ i j, G.Adj (f i) (f j) ↔ nineteenUniqueWitnessGraph.Adj i j) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) = 0 := by
  have h := nine_anchor_unique_sum_le_witness_budget hG hNo14 hI hSize f hR hRel nineteenUniqueWitnessData
  rw [nineteen_unique_excluded_vertices_card, Nat.sub_self] at h
  exact Nat.eq_zero_of_le_zero h

end Erdos151.Order67
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="McKay's pinned r45extreme.tar.gz")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    check_hash(args.archive, CATALOGUE_SHA256)
    with tarfile.open(args.archive, "r:gz") as archive:
        member = archive.extractfile(f"r45extreme/r45{ORDER}.{EDGES}.g6")
        if member is None:
            raise ValueError("The archive did not contain the expected graph6 file.")
        [line] = member.read().splitlines()
    data = source(graph6_neighbors(line, ORDER, EDGES)).encode("utf-8")
    path = Path(__file__).resolve().with_name(SOURCE_NAME)
    if args.check:
        if path.read_bytes().replace(b"\r\n", b"\n") != data:
            raise SystemExit("The Lean witness source differs from the generated source.")
        print(f"Checked {ORDER} ordinary-unique exclusions.")
    else:
        path.write_bytes(data)


if __name__ == "__main__":
    main()
