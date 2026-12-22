import Order67NineAnchorUniqueWitnesses
import Order67TriangleFreeAtlasEightBase

/-! Generated witnesses for the order-19, 57-edge Ramsey graph. -/
namespace Erdos151.Order67

def nineteenUniqueWitnessRows : Array Nat := #[78160, 169504, 287936, 363264, 151937, 207874, 274949, 411668, 114713, 299082, 57382, 458920, 131667, 66661, 34196, 18186, 10537, 6322, 2764]

private def nineteenUniqueWitnessData : List (Fin 19 × NineUniqueExclusion 19) := [
  (0, ⟨4, 8, ⟨8, {1, 2, 3}⟩, ⟨4, {1, 2, 11}⟩⟩),
  (1, ⟨5, 10, ⟨10, {0, 2, 3}⟩, ⟨5, {0, 3, 7}⟩⟩),
  (2, ⟨6, 13, ⟨13, {1, 3, 4}⟩, ⟨6, {1, 3, 4}⟩⟩),
  (3, ⟨8, 15, ⟨15, {1, 6, 7}⟩, ⟨8, {0, 2, 5}⟩⟩),
  (4, ⟨0, 8, ⟨8, {1, 2, 3}⟩, ⟨0, {1, 2, 11}⟩⟩),
  (5, ⟨1, 10, ⟨10, {0, 2, 3}⟩, ⟨1, {0, 3, 7}⟩⟩),
  (6, ⟨0, 12, ⟨12, {1, 3, 7}⟩, ⟨0, {3, 5, 7}⟩⟩),
  (7, ⟨2, 14, ⟨14, {0, 1, 3}⟩, ⟨2, {0, 1, 3}⟩⟩),
  (8, ⟨0, 4, ⟨4, {1, 2, 11}⟩, ⟨0, {1, 2, 11}⟩⟩),
  (9, ⟨1, 12, ⟨12, {0, 2, 11}⟩, ⟨1, {2, 5, 8}⟩⟩),
  (10, ⟨1, 5, ⟨5, {0, 3, 7}⟩, ⟨1, {0, 3, 7}⟩⟩),
  (11, ⟨3, 16, ⟨16, {0, 1, 2}⟩, ⟨3, {1, 2, 4}⟩⟩),
  (12, ⟨0, 4, ⟨4, {2, 3, 5}⟩, ⟨0, {2, 3, 5}⟩⟩),
  (13, ⟨0, 6, ⟨6, {1, 3, 7}⟩, ⟨0, {1, 3, 4}⟩⟩),
  (14, ⟨2, 7, ⟨7, {0, 1, 3}⟩, ⟨2, {0, 1, 3}⟩⟩),
  (15, ⟨1, 9, ⟨9, {0, 2, 11}⟩, ⟨1, {0, 2, 5}⟩⟩),
  (16, ⟨0, 8, ⟨8, {1, 14, 18}⟩, ⟨0, {1, 6, 7}⟩⟩),
  (17, ⟨1, 5, ⟨5, {0, 2, 3}⟩, ⟨1, {0, 2, 3}⟩⟩),
  (18, ⟨2, 6, ⟨6, {0, 5, 15}⟩, ⟨2, {1, 4, 16}⟩⟩)]

def nineteenUniqueWitnessGraph : SimpleGraph (Fin 19) := atlasGraphOfRows nineteenUniqueWitnessRows

instance : DecidableRel nineteenUniqueWitnessGraph.Adj :=
  inferInstanceAs (DecidableRel (atlasGraphOfRows nineteenUniqueWitnessRows).Adj)

set_option maxHeartbeats 0 in
theorem nineteen_unique_excluded_vertices_card :
    (nineUniqueExcludedVertices nineteenUniqueWitnessGraph nineteenUniqueWitnessData).card = 19 := by
  decide +kernel

open Finset SimpleGraph TwelveAnchorFloor in
open Classical in
theorem nineteen_labeled_residue_unique_sum_eq_zero {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (f : Fin 19 ↪ Fin 67)
    (hR : univ.map f = residue (G := G) I)
    (hRel : ∀ i j, G.Adj (f i) (f j) ↔ nineteenUniqueWitnessGraph.Adj i j) :
    (∑ a ∈ I, (ordinaryUnique (G := G) I (residue (G := G) I) a).card) = 0 := by
  have h := nine_anchor_unique_sum_le_witness_budget hG hNo14 hI hSize f hR hRel nineteenUniqueWitnessData
  rw [nineteen_unique_excluded_vertices_card, Nat.sub_self] at h
  exact Nat.eq_zero_of_le_zero h

end Erdos151.Order67
