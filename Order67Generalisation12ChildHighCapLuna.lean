import Order67Generalisation12ElementaryChildFloorLuna

/-! High-count sharpens for root deletions. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped Classical

/-- Deleting a high root and any part of its neighbourhood removes at least that high from the
inherited child. This sharpens the usual monotonicity of the high count by one. -/
theorem highCount_rootDeletion_le_sub_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V)
    (hI : I ⊆ L.graph.neighborFinset v)
    (hv : 6 ≤ L.forbidden.degree v) :
    highCount (induceLabelled L (rootDeletionVertices L.graph v I)) + 1 ≤
      highCount L := by
  classical
  let A := rootDeletionVertices L.graph v I
  have hvA : v ∉ A := by
    intro hvA
    change v ∈ I ∪ L.graphᶜ.neighborFinset v at hvA
    rcases mem_union.mp hvA with hvI | hvComp
    · have hvN : v ∉ L.graph.neighborFinset v := by simp
      exact hvN (hI hvI)
    · have hvCompN : v ∉ L.graphᶜ.neighborFinset v := by simp
      exact hvCompN hvComp
  let e : {x // x ∈ A} ↪ V := Function.Embedding.subtype _
  let H := (highVertices (induceLabelled L A)).map e
  have hH : H ⊆ highVertices L \ {v} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simp only [highVertices, mem_filter, mem_univ, true_and] at hy
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · have hHi : 6 ≤ L.forbidden.degree y.1 :=
        hy.trans (forbidden_degree_le_of_induce L A y)
      simpa [highVertices, e] using hHi
    · intro hEq
      have hyv : y.1 = v := by simpa [e] using hEq
      exact hvA (hyv ▸ y.2)
  have hCard := card_le_card hH
  have hvH : v ∈ highVertices L := by simp [highVertices, hv]
  have hDiff : (highVertices L \ {v}).card + 1 = (highVertices L).card := by
    have hPartition := card_sdiff_add_card_inter (highVertices L) ({v} : Finset V)
    have hInter : (highVertices L ∩ ({v} : Finset V)).card = 1 := by simp [hvH]
    rw [hInter] at hPartition
    simpa using hPartition
  calc
    highCount (induceLabelled L A) + 1 = H.card + 1 := by
      simp [highCount, H, e]
    _ ≤ (highVertices L \ {v}).card + 1 := Nat.add_le_add_right hCard 1
    _ = highCount L := by simpa [highCount] using hDiff

/-- Deleting any high root leaves at most twelve highs when the parent has at most thirteen. -/
theorem high_root_child_has_high_cap12
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V)
    (hI : I ⊆ L.graph.neighborFinset v)
    (hb : 6 ≤ L.forbidden.degree v)
    (hH : highCount L ≤ 13) :
    highCount (induceLabelled L (rootDeletionVertices L.graph v I)) ≤ 12 := by
  have hDrop := highCount_rootDeletion_le_sub_one L v I hI hb
  omega

#print axioms highCount_rootDeletion_le_sub_one
#print axioms high_root_child_has_high_cap12

end Erdos151.Order67.Generalisation12.Luna
