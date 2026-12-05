import Order67TriangleFreeTwelveLowAtlasCheck
import Order67TriangleFreeTwelveLowAtlasData
import Order67ResidualTwelveExactAtlasWitness

/-! Certified isomorphisms for the low-edge twelve-vertex triangle-free cuts. -/
namespace Erdos151.Order67

open SimpleGraph

structure TriangleFreeTwelveCutWitness where
  masks : List Nat
  target : Nat
  images : Array Nat

def triangleFreeTwelveCutWitnessCheck (outside : Array Nat) (entry : TriangleFreeTwelveCutWitness) : Bool :=
  residualTwelveAtlasRowCheck 8 3 outside #[0, 0, 0] triangleFreeTwelveLowGraphs
    ⟨entry.masks, .iso entry.target entry.images⟩

theorem triangle_free_twelve_cut_iso_of_checks {far outside : Array Nat} {budget : Nat}
    (rows : List TriangleFreeTwelveCutWitness) (masks : Nat → Nat)
    (hRows : ∀ i : Fin 3, masks i.val ∈ triangleFreeTwelveRootRowOptions far)
    (hPair : ∀ i j : Fin 3, i < j →
      (rootedCutPackedTables 8 far).touching.testBit (masks i.val ||| masks j.val) = true)
    (hLeaf : triangleFreeTwelveRootLeaf far outside budget (fun i => masks i.val) = true)
    (hCoverage : triangleFreeTwelveRootRowsCovered far outside budget (rows.map TriangleFreeTwelveCutWitness.masks) = true)
    (hWitnesses : rows.all (triangleFreeTwelveCutWitnessCheck outside) = true) :
    ∃ B ∈ residualTwelveAtlasGraphs triangleFreeTwelveLowGraphs,
      Nonempty (residualRootGraph 8 3 outside #[0,0,0] masks ≃g B) := by
  have hKey := triangle_free_twelve_root_mask_key_covered (masks := fun i => masks i.val)
    hRows hPair hLeaf hCoverage
  obtain ⟨entry, hEntry, hMasks⟩ := List.mem_map.mp hKey
  obtain ⟨B, hB, ⟨iso⟩⟩ := residual_twelve_atlas_iso_sound outside #[0,0,0]
    triangleFreeTwelveLowGraphs entry.masks entry.target entry.images (List.all_eq_true.mp hWitnesses _ hEntry)
  have hAt (i : Nat) (hi : i < 3) : entry.masks[i]?.getD 0 = masks i := by
    rw [hMasks]
    interval_cases i <;> rfl
  rw [residual_root_graph_masks_eq outside #[0,0,0] hAt] at iso
  exact ⟨B, hB, ⟨iso⟩⟩

end Erdos151.Order67
