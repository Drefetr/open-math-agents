import Order67ElevenAnchorAnchorSortedTuples
import Order67ResidualDensityRootAtlas

/-! Computable residual rows for complement-atlas representatives. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- Numeric adjacency row of the complement of an atlas representative. -/
def elevenAtlasResidualRow {z : Nat} (code : Array Nat) (i : Fin z) : Nat :=
  rootMaskCode (univ.filter ((atlasGraphOfRows (n := z) code)ᶜ.Adj i))

theorem eleven_atlas_residual_row_bit {z : Nat} (code : Array Nat) (i j : Fin z) :
    (elevenAtlasResidualRow code i).testBit j.val = true ↔
      ((atlasGraphOfRows (n := z) code)ᶜ).Adj i j := by
  simp [elevenAtlasResidualRow]

open Classical in
/-- Atlas rows and physical rows have the same numeric masks whenever their
adjacency relations agree. -/
theorem eleven_anchor_atlas_rows_eq
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67))) (code : Array Nat)
    (hAdj : ∀ i j, G.Adj (f i).1 (f j).1 ↔
      ((atlasGraphOfRows (n := z) code)ᶜ).Adj i j) :
    elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))) =
      elevenAtlasResidualRow code := by
  funext i
  unfold elevenResidualRow elevenAtlasResidualRow
  apply congrArg rootMaskCode
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact hAdj i j

open Classical in
/-- A physical atlas labeling has a sorted anchor labeling represented in the
finite record search for the atlas's executable rows. -/
theorem eleven_anchor_atlas_sorted_records_mem
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (code : Array Nat)
    (hAdj : ∀ i j, G.Adj (f i).1 (f j).1 ↔
      ((atlasGraphOfRows (n := z) code)ᶜ).Adj i j) :
    ∃ g' : Fin 11 ≃ (I : Set (Fin 67)),
      let records := List.ofFn fun k : Fin 11 =>
        ((privateGroup (G := G) I (g' k).1).card, elevenAnchorLinkMask f (g' k).1)
      records ∈ elevenSortedAnchorRecords (elevenAtlasResidualRow (z := z) code) 0 (records.map Prod.fst) := by
  apply eleven_anchor_actual_sorted_records_mem hG hNo14 hI hSize f g
  intro i j
  exact (eleven_atlas_residual_row_bit code i j).trans (hAdj i j).symm

end Erdos151.Order67
