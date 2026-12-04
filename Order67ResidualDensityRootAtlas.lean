import Order67TriangleFreeAtlasEightComplete
import Order67TriangleFreeAtlasFiniteCheck
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Classify the triangle-free root-side graphs with independence at most
three by checked witnesses for the excluded atlas indices. -/
namespace Erdos151.Order67

open SimpleGraph

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private abbrev AtlasFourWitness (rows : Array Nat) (n mask : Nat) : Prop :=
  atlasIndependentCheck (atlasGraphOfRows rows) (atlasMaskOfNat n mask) = true ∧
    (atlasMaskOfNat n mask).card = 4

private theorem atlas_cover_with_witnesses {n m : Nat} {G : SimpleGraph (Fin n)}
    (rows : Array (Array Nat)) (good : List Nat) (witnesses : Array Nat)
    (hWitness : ∀ i : Fin m, i.val ∉ good →
      AtlasFourWitness (rows[i.val]?.getD #[]) n (witnesses[i.val]?.getD 0))
    (hCover : ∃ Q, Q ∈ atlasGraphList (n := n) (m := m) rows ∧ Nonempty (G ≃g Q))
    (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin m, i.val ∈ good ∧ Nonempty (G ≃g atlasGraphOfRows (n := n) (rows[i.val]?.getD #[])) := by
  obtain ⟨Q, hQ, ⟨f⟩⟩ := hCover
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  refine ⟨i, ?_, ⟨f⟩⟩
  by_contra hi
  obtain ⟨hIndependent, hCard⟩ := hWitness i hi
  have hInd := (atlasIndependentCheck_true_iff _ _).mp hIndependent
  have hQFree := hFree.comap (Embedding.complEquiv f.symm.toEmbedding).isContained
  exact hQFree _ ⟨fun x hx y hy hxy => (compl_adj _ _ _).mpr ⟨hxy, hInd x hx y hy⟩, hCard⟩

def residualAtlasGood4 : List Nat := [1, 2, 3, 4, 5, 6]

private def witnesses4 : Array Nat := #[
  15, 0, 0, 0, 0, 0, 0]

private theorem atlas_witnesses_4 :
    ∀ i : Fin 7, i.val ∉ residualAtlasGood4 →
      AtlasFourWitness (atlasLevel4Rows[i.val]?.getD #[]) 4 (witnesses4[i.val]?.getD 0) := by
  decide +kernel

theorem residual_atlas_cover_4 (G : SimpleGraph (Fin 4))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 7, i.val ∈ residualAtlasGood4 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 4) (atlasLevel4Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel4Rows residualAtlasGood4 witnesses4
    atlas_witnesses_4 (atlasEightCover4 G hTri) hFree

def residualAtlasGood5 : List Nat := [3, 4, 5, 7, 8, 9, 10, 11, 13]

private def witnesses5 : Array Nat := #[
  15, 15, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, 15, 0]

private theorem atlas_witnesses_5 :
    ∀ i : Fin 14, i.val ∉ residualAtlasGood5 →
      AtlasFourWitness (atlasLevel5Rows[i.val]?.getD #[]) 5 (witnesses5[i.val]?.getD 0) := by
  decide +kernel

theorem residual_atlas_cover_5 (G : SimpleGraph (Fin 5))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 14, i.val ∈ residualAtlasGood5 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel5Rows residualAtlasGood5 witnesses5
    atlas_witnesses_5 (atlasEightCover5 G hTri) hFree

def residualAtlasGood6 : List Nat := [9, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 28, 31, 32, 33]

private def witnesses6 : Array Nat := #[
  15, 15, 15, 23, 15, 39, 15, 27, 39, 0, 15, 27, 15, 15, 0, 0, 0, 29, 0, 0,
  0, 0, 23, 0, 0, 0, 15, 15, 0, 15, 15, 0, 0, 0, 27, 15, 15, 15]

private theorem atlas_witnesses_6 :
    ∀ i : Fin 38, i.val ∉ residualAtlasGood6 →
      AtlasFourWitness (atlasLevel6Rows[i.val]?.getD #[]) 6 (witnesses6[i.val]?.getD 0) := by
  decide +kernel

theorem residual_atlas_cover_6 (G : SimpleGraph (Fin 6))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 38, i.val ∈ residualAtlasGood6 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 6) (atlasLevel6Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel6Rows residualAtlasGood6 witnesses6
    atlas_witnesses_6 (atlasEightCover6 G hTri) hFree

def residualAtlasGood7 : List Nat := [40, 46, 55, 56, 57, 63, 70, 76, 88]

private def witnesses7 : Array Nat := #[
  15, 15, 15, 15, 15, 15, 15, 23, 15, 39, 15, 15, 15, 15, 43, 27, 75, 27, 75, 39,
  51, 15, 15, 15, 99, 99, 15, 15, 15, 15, 15, 75, 27, 39, 15, 15, 15, 15, 53, 77,
  0, 29, 53, 29, 29, 57, 0, 77, 29, 75, 51, 99, 75, 27, 51, 0, 0, 0, 30, 71,
  39, 99, 23, 0, 60, 15, 15, 15, 15, 75, 0, 15, 15, 15, 15, 71, 0, 30, 71, 15,
  15, 15, 27, 23, 15, 15, 15, 15, 0, 46, 29, 51, 27, 57, 53, 57, 39, 15, 15, 15,
  15, 15, 51, 15, 29, 15, 15]

private theorem atlas_witnesses_7 :
    ∀ i : Fin 107, i.val ∉ residualAtlasGood7 →
      AtlasFourWitness (atlasLevel7Rows[i.val]?.getD #[]) 7 (witnesses7[i.val]?.getD 0) := by
  decide +kernel

theorem residual_atlas_cover_7 (G : SimpleGraph (Fin 7))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 107, i.val ∈ residualAtlasGood7 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel7Rows residualAtlasGood7 witnesses7
    atlas_witnesses_7 (atlasEightCover7 G hTri) hFree

def residualAtlasGood8 : List Nat := [211, 215, 243]

private def witnesses8 : Array Nat := #[
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 23, 23, 23, 23, 23, 15,
  39, 15, 15, 15, 15, 71, 15, 15, 15, 15, 15, 23, 23, 15, 15, 15, 15, 15, 43, 27,
  75, 27, 27, 27, 27, 27, 75, 27, 27, 23, 39, 71, 23, 23, 23, 51, 51, 147, 51, 15,
  15, 15, 15, 43, 135, 15, 15, 15, 15, 23, 23, 15, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 15, 15, 15, 15, 15, 15, 43, 27, 27, 39, 23, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 39, 15, 27, 15, 15, 85, 53, 149, 53, 149, 77, 101, 29, 29, 29, 197, 197, 29,
  29, 29, 29, 29, 149, 53, 77, 29, 29, 29, 29, 141, 29, 29, 197, 197, 85, 149, 29, 29,
  101, 149, 53, 141, 149, 141, 29, 197, 75, 27, 147, 51, 51, 147, 51, 147, 43, 27, 27, 27,
  139, 139, 43, 27, 27, 27, 75, 27, 27, 99, 153, 153, 57, 105, 57, 57, 46, 89, 57, 153,
  57, 153, 23, 71, 71, 39, 39, 195, 135, 23, 23, 135, 135, 195, 23, 23, 163, 71, 23, 23,
  23, 23, 39, 23, 113, 197, 101, 195, 113, 60, 113, 0, 195, 51, 113, 0, 60, 15, 15, 15,
  15, 15, 15, 15, 135, 135, 15, 15, 15, 15, 15, 15, 15, 15, 15, 163, 15, 15, 15, 15,
  15, 15, 105, 0, 141, 165, 45, 77, 195, 225, 225, 225, 147, 195, 15, 15, 15, 15, 15, 15,
  139, 27, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 139, 27, 27, 27, 15, 15, 23, 23,
  23, 15, 15, 15, 15, 15, 27, 15, 15, 29, 29, 197, 29, 147, 89, 195, 147, 71, 15, 15,
  15, 15, 15, 71, 197, 15, 197, 51, 135, 27, 39, 39, 15, 15, 15, 15, 15, 15, 15, 15,
  15, 15, 27, 39, 39, 15, 27, 23, 23, 23, 15, 39, 15, 15, 15, 15, 15, 15, 15, 39,
  23, 15, 141, 57, 57, 149, 149, 53, 165, 165, 29, 29, 153, 51, 153, 15, 15, 15, 102, 15,
  15, 51, 51, 99, 99, 99, 99, 75, 15, 15, 15, 15, 27, 27, 39, 15, 39, 39, 23, 23,
  23, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 27, 39, 15, 27, 15, 15, 113,
  71, 23, 15, 15, 15, 27, 39, 15, 15, 15]

private theorem atlas_witnesses_8 :
    ∀ i : Fin 410, i.val ∉ residualAtlasGood8 →
      AtlasFourWitness (atlasLevel8Rows[i.val]?.getD #[]) 8 (witnesses8[i.val]?.getD 0) := by
  decide +kernel

theorem residual_atlas_cover_8 (G : SimpleGraph (Fin 8))
    (hTri : AtlasTriangleFree G) (hFree : Gᶜ.CliqueFree 4) :
    ∃ i : Fin 410, i.val ∈ residualAtlasGood8 ∧
      Nonempty (G ≃g atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])) := by
  exact atlas_cover_with_witnesses atlasLevel8Rows residualAtlasGood8 witnesses8
    atlas_witnesses_8 (atlasEightCover8 G hTri) hFree

end Erdos151.Order67
